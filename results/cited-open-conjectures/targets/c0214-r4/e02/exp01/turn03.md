```python
from math import comb, factorial, prod
from fractions import Fraction
from time import monotonic
from functools import cache
import sympy as sp

start = monotonic()

def cells(C, nu):
    return [(i, i+j) for i, b in enumerate(C)
            for j in range(nu[i] if i < len(nu) else 0, b)]

def marked_kernel(C, nu):
    D = cells(C, nu)
    n = len(D)
    bits = {p: 1 << s for s,p in enumerate(D)}
    top = sum(b for (i,j),b in bits.items() if not i)
    right = sum(b for (i,j),b in bits.items() if j == C[0]-1)
    W = (n**n).bit_length()+1
    mask = (1 << W)-1

    def chains(exclude, rev):
        F = {0:1}
        states = [(0,0)]
        d = 1 if rev else -1
        for i,j in (reversed(D) if rev else D):
            b = bits[i,j]
            if b & exclude:
                continue
            req = bits.get((i+d,j),0) | bits.get((i,j+d),0)
            extra = []
            for I,M in states:
                if I & req != req:
                    continue
                T = I|b
                K = (M & ~req)|b
                sub = K
                a = 0
                while sub:
                    v = F[T^sub]
                    a += v if sub.bit_count() & 1 else -v
                    sub = (sub-1)&K
                F[T] = (a << W)+a+((-1)**T.bit_count() if T==K else 0)
                extra.append((T,K))
            states.extend(extra)
        return F

    F,G = chains(right, False), chains(top, True)
    allowed = ((1<<n)-1)^right
    packed = [0]*n
    for U,s in G.items():
        T = allowed & ~U
        a = F[T]
        a += a >> W if T else 0
        r = 0
        while s:
            packed[r] += a*(s&mask)
            r += 1
            s >>= W
    h = [[0]*k for k in range(n+1)]
    for r,s in enumerate(packed):
        k = r+1
        while s:
            h[k][r] = s&mask
            s >>= W
            k += 1

    # Beta integration: [t]P_L = integral_0^1 x^(L-1) K(x) dx,
    # K(x) = sum_i g_i x^i (1-x)^(n-i).
    # At stage k homogenize the previous terms by x+(1-x), then add h(k,k-r).
    g = []
    for k in range(1,n+1):
        sign = 1 if k&1 else -1
        g = [a+b+sign*c*v for a,b,c,v in zip(g+[0],[0]+g,binoms(k-1),h[k])]
    return g

@cache
def binoms(d):
    return tuple(comb(d,i) for i in range(d+1))

def moments(g,L):
    n = len(g)
    return sum(Fraction(v*factorial(n-i),prod(range(L+i,L+n+1)))
               for i,v in enumerate(g) if v)

def sign(g):
    if min(g)>=0:
        assert max(g)>0
        return None, False, False
    # Mixed signs in the beta representation are not a witness.
    p = []
    n = len(g)
    for i in reversed(range(n)):
        p = [(i+1)*v+w for v,w in zip(p+[0],[0]+p)]
        p[0] += g[i]*factorial(n-i)
    while len(p)>1 and p[-1]==0:
        p.pop()
    if min(p)>=0:
        return None, True, False
    assert any(p)
    X = sp.Symbol("X")
    poly = sp.Poly.from_list(p[::-1],gens=X)
    tested = {0}
    for (a,b),m in poly.intervals(inf=0,eps=sp.Rational(1,4)):
        tested.update(range(max(0,int(sp.floor(a))-1),int(sp.ceiling(b))+2))
    return next((x+1 for x in sorted(tested) if poly.eval(x)<0),None), True, True

def independent(lam,mu):
    D = cells(lam,mu)
    bit = {c:1<<s for s,c in enumerate(D)}
    masks = [0]
    for (i,j),b in bit.items():
        req = bit.get((i-1,j),0) | bit.get((i,j-1),0)
        masks += [I|b for I in masks if I&req==req]
    pos = {I:i for i,I in enumerate(masks)}
    edges = [[(pos[I^b],i) for i,I in enumerate(masks) if I&b and (I^b) in pos]
             for b in bit.values()]
    v = [1]+[0]*(len(masks)-1)
    ck = []
    for _ in D:
        z = v[:]
        for es in edges:
            for a,b in es:
                z[b] += z[a]
        v = [j-i for i,j in zip(v,z)]
        ck.append(v[-1])
    return ck,sum(Fraction((-1)**i*v,i+1) for i,v in enumerate(ck))

def inspect(C,nu,verify=False):
    g = marked_kernel(C,nu)
    L,mixed,roots = sign(g)
    if L or verify:
        ell = L or 3
        lam,mu = (C[0]+ell,)+C,(C[0],)+nu
        ck,val = independent(lam,mu)
        assert val == moments(g,ell)
        if L:
            print("WITNESS",C,nu,L,"lambda",lam,"mu",mu,"c_k",ck,"[t]",val,flush=True)
            raise SystemExit
    return g,mixed,roots

for C,nu,v in [((6,4,2),(),Fraction(2087,34118094920)),
               ((8,6,5,3,1),(5,2),Fraction(927097,4220787296158290))]:
    g,_,_ = inspect(C,nu,True)
    assert moments(g,96)==v
    print("seed beta weights",C,nu,[(i,v) for i,v in enumerate(g) if v],flush=True)

# The family attaining each b=6,...,10 minimum at L=96 in the preceding run.
for b in range(6,81):
    C = (b,b-2)+tuple(range(b-4,0,-1))
    nu = (b-2,)+tuple(range(b-4,1,-1))
    g,mixed,roots = inspect(C,nu,verify=b in (6,10,20))
    if b<=15 or b in (20,40,80):
        print("extremal family b",b,"n",len(g),"nonzero beta weights",
              [(i,v) for i,v in enumerate(g) if v],flush=True)

def cores(n):
    yield (n,),()
    for u in range(1,n):
        for C,nu in cores(n-u):
            v = nu[0] if nu else 0
            for a in range(max(0,C[0]+1-u),C[0]+1):
                if a>v or a==v==0:
                    yield (a+u,)+C, ((a,)+nu if a else ())

# Beyond size 14, prioritize the genuinely shifted cases: with at most one
# surviving diagonal cell, the row starts and ends of the attached diagram
# are both weakly decreasing, hence the ordinary skew theorem already applies.
for n in range(1,21):
    total = mixedcount = rootcount = 0
    worst = None
    for C,nu in cores(n):
        if len(C)-len(nu)<2:
            continue
        if total%128==0 and monotonic()-start>255:
            print("partial n",n,"tested",total,"mixed beta signs",mixedcount,
                  "root isolations",rootcount,"most negative beta weight",worst,flush=True)
            raise SystemExit
        g,mixed,roots = inspect(C,nu)
        total += 1
        mixedcount += mixed
        rootcount += roots
        if mixed and (worst is None or min(g)<worst[0]):
            worst = (min(g),C,nu,g)
    print("complete n",n,"tested",total,"mixed beta signs",mixedcount,
          "root isolations",rootcount,"most negative beta weight",worst,flush=True)
```
