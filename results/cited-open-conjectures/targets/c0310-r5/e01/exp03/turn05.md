```python
from math import comb, prod
from time import monotonic
from sympy.external.gmpy import MPZ
import sys

sys.set_int_max_str_digits(0)
start = monotonic()

# m_n(a,b) = (a+b)^n Q_n(ab/(a+b)^2).
def factors(n):
    return [(h*(n+1-h), (n+1-2*h)**2) for h in range(1,n//2+1)]

def interpolate(v):
    c, f = [], 1
    while v:
        q, rem = divmod(v[0], f)
        assert not rem
        c.append(q)
        f *= len(c)
        v = [y-x for x,y in zip(v,v[1:])]
    p = [c[-1]]
    for j in range(len(c)-2,-1,-1):
        p = [c[j]-j*p[0]] + [x-j*y for x,y in zip(p,p[1:])] + [p[-1]]
    return list(map(int,p))

def dot(c,m,n):
    return sum(x*y for x,y in zip(c,m[n:]))

def vectors(m,r):
    old,C,H,U = [],[MPZ(1)],MPZ(1),MPZ(0)
    for k in range(r):
        h,u = dot(C,m,k),dot(C,m,k+1)
        E = [0]+C
        for i in range(k+1):
            q,rem = divmod(U*C[i]-(h*old[i] if i<k else 0),H)
            assert not rem
            E[i] += q
        assert E[k]==0 and E[-1]==H
        if k==r-1:
            return C,E
        V = []
        for x,y in zip(E,C+[0]):
            q,rem = divmod(h*x-u*y,H)
            assert not rem
            V.append(q)
        assert h
        old,C,H,U = C,V,h,u

def ordinary(p,d):
    return [sum(x*comb(d-2*j,k-j) for j,x in enumerate(p[:k+1]))
            for k in range(d//2+1)]

mom = []
def moments_through(n):
    for j in range(len(mom),n+1):
        p = [(j+1)//2 if j%2 else 1]
        for a,b in factors(j):
            p = [a*p[0]]+[a*y+b*x for x,y in zip(p,p[1:])]+[b*p[-1]]
        mom.append(p)

def bitrange(polys):
    lo,hi = None,0
    for p in polys:
        bits = [abs(c).bit_length() for c in p if c]
        if bits:
            lo = min(bits) if lo is None else min(lo,min(bits))
            hi = max(hi,max(bits))
    return lo,hi

def pack(p,w):
    return MPZ(int.from_bytes(b''.join(c.to_bytes(w,'little') for c in p),'little'))

def exact_check(r,e,g,I,C):
    D = r*(r-1)+e+g
    p = [0]*(D//2+1)
    for i,c in zip(I,C):
        q = mom[i+r-1+g]
        for j,x in enumerate(c):
            for k,y in enumerate(q):
                p[j+k] += x*y
    if min(p)<0 or p[0]<=0:
        v = ordinary(p,D)
        if min(v)<0:
            k = next(k for k,x in enumerate(v) if x<0)
            print("NEGATIVE",dict(r=r,e=e,g=g,I=I,J=[*range(r-1),r-1+g],
                  a_degree=D-k,b_degree=k,coefficient=v[k]),flush=True)
            raise SystemExit
        return min(v)>0
    return True

for r in range(17,29):
    I = [[*range(r-1),r-1+e] for e in (0,1)]
    deg = [[(r-1)**2+e-i for i in I[e]] for e in (0,1)]
    samples = [[[] for _ in rows] for rows in I]
    fac = [factors(n) for n in range(2*r)]
    for z in range(max(deg[1])//2+1):
        m = [MPZ(((n+1)//2 if n%2 else 1)*prod(a+b*z for a,b in f))
             for n,f in enumerate(fac)]
        V = vectors(m,r)
        for e in (0,1):
            for i,d,v in zip(I[e],deg[e],samples[e]):
                if 2*z<=d:
                    v.append(V[e][i])
    C = [[interpolate(v) for v in group] for group in samples]
    cut = [2,2]
    for e in (0,1):
        pos = []
        for h,(p,d) in enumerate(zip(C[e],deg[e])):
            half = ordinary(p,d)
            a = [(-1)**(h+r-1)*half[min(k,d-k)] for k in range(d+1)]
            assert min(a)>0
            pos.append(a)
        for h in range(r-2,-1,-2):
            i,j = I[e][h:h+2]
            den = pos[h+1]
            for _ in range(j-i):
                den = [den[0]]+[x+y for x,y in zip(den,den[1:])]+[den[-1]]
            num = pos[h]
            assert len(num)==len(den)
            multiplier = max((x+y-1)//y for x,y in zip(num,den))
            while prod(r-1+cut[e]+v for v in range(i+1,j+1))<multiplier:
                cut[e] += 1
    print("r",r,"infinite ordinary-coefficient tails certified from",cut,flush=True)

    # For smaller gaps, bound the *full* determinant coefficientwise in
    # the gamma basis. Round positive products down and negative products
    # up, with common power-of-two divisors for every term in a block.
    # A failed lower bound triggers exact reconstruction, not rejection.
    checked = coeffs = fallbacks = nonstrict = 0
    for e in (0,1):
        rows,cs = I[e],C[e]
        cl,ch = bitrange(cs)
        sc = max(0,cl-64)
        cup = (1<<sc)-1
        for g0 in range(2,cut[e],24):
            if monotonic()-start>272:
                print("TIME STOP; additional finite minors completed at this rank",checked,flush=True)
                raise SystemExit
            g1 = min(cut[e]-1,g0+23)
            first,last = r-1+g0,r-1+g1+rows[-1]
            moments_through(last)
            ms = mom[first:last+1]
            ml,mh = bitrange(ms)
            sm = max(0,ml-64)
            mup = (1<<sm)-1
            Dmax = r*(r-1)+e+g1
            w = (ch-sc+mh-sm+(4*r*(Dmax+1)).bit_length()+12)//8+1
            B = 1<<(8*w)
            signmask = MPZ(int.from_bytes((bytes(w-1)+b'\x80')*(Dmax//2+1),'little'))
            lower = [pack([x>>sm for x in p],w) for p in ms]
            upper = [pack([(x+mup)>>sm for x in p],w) for p in ms]
            pc = [(i,pack([max(x,0)>>sc for x in p],w)) for i,p in zip(rows,cs) if max(p)>0]
            nc = [(i,pack([(max(-x,0)+cup)>>sc for x in p],w)) for i,p in zip(rows,cs) if min(p)<0]
            for g in range(g0,g1+1):
                u = g-g0
                L = sum(c*lower[u+i] for i,c in pc)-sum(c*upper[u+i] for i,c in nc)
                # Every signed digit has magnitude < B/2. If any is
                # negative, the first negative digit sets its sign bit.
                if L<0 or L & signmask or not (L & (B-1)):
                    fallbacks += 1
                    nonstrict += not exact_check(r,e,g,rows,cs)
                checked += 1
                coeffs += r*(r-1)+e+g+1
    print("COMPLETE ALL GAPS",r,"finite minors",checked,"ordinary coefficients",coeffs,
          "exact fallbacks",fallbacks,"nonstrict finite minors",nonstrict,
          "elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>240:
        break
```
