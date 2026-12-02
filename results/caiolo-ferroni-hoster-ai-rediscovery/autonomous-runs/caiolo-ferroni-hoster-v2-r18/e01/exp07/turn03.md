```python
from math import comb, gcd
from functools import cache
from fractions import Fraction
import sympy as sp

R = 40
x = sp.Symbol("x")

@cache
def S(i,k):
    if i == k: return 1
    if not 1 <= k < i: return 0
    return S(i-1,k-1) + k*S(i-1,k)

def add(delta,h,d,c):
    for j,b in enumerate(h):
        v = c*b
        delta[j] += v
        delta[j+d+1] -= v

def finish(delta,D):
    z = (-1)**(D+1)
    h = []
    for b in delta[:-1]:
        z += b
        h.append(z)
    assert h == h[::-1] and min(h) > 0
    return tuple(h)

# The upper interval at type (k,l) is the natural split lattice (k,l).
# Solve ((xA-B)/(x-1))H=A, A_st=(-x)^d, B_st=(-1)^d.
split = {}
for D in range(1,R+1):
    for p in range(1,D+2):
        n = D+1-p
        delta = [0]*(D+1)
        for k in range(1,p+1):
            for l in range(n+1):
                d = D+1-k-l
                if 0 < d < D:
                    add(delta,split[k,l],d,(-1)**(d+1)*S(p,k)*comb(n,l)*k**(n-l))
        split[p,n] = finish(delta,D)

# Above S_j (j>0) one sees a tipped arm lattice; above J_j one
# sees a Boolean lattice. Deleting the tip removes just J_0.
@cache
def tipped(m):
    T = []
    for n in range(R):
        D = n+1
        delta = [0]*(D+1)
        for j in range(1,n+1):
            add(delta,T[n-j],j,(-1)**(j+1)*comb(n,j)*m**j)
        for j in range(n):
            add(delta,split[1,n-j],j+1,(-1)**j*comb(n,j))
        T.append(finish(delta,D))
    return T

def arm(m,n,tip):
    h = tipped(m)[n]
    if tip: return h
    a = split[1,n]
    return tuple(v-b-c for v,b,c in zip(h,(0,)+a,a+(0,)))

def gamma(h):
    d = len(h)-1
    g = []
    for i in range(d//2+1):
        g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    return tuple(g)

assert split[3,10][0] == 118098
assert gamma(split[3,10]) == (118098,150338396,9062423104,94394946720,214507497472,82616308736)
assert all(split[2,n] == tipped(2)[n] for n in range(1,R))

def sturm(g):
    f = sp.Poly.from_list(g[::-1],x,domain=sp.ZZ).sqf_part()
    seq = [f,f.diff()]
    while seq[-1].degree()>0:
        a,b = seq[-2:]
        c = a.prem(b)
        if b.LC()>0 or (a.degree()-b.degree()+1)%2==0: c = -c
        assert not c.is_zero
        seq.append(c.primitive()[1])
    def var(z):
        s = [bool(a>0) for a in z if a!=0]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return (int(f.degree()),var([p.LC()*(-1)**p.degree() for p in seq]),
            var([p.nth(0) for p in seq]))

def check(h,key):
    g = gamma(h)
    D,v,w = sturm(g)
    if D != v-w or min(g)<=0:
        print("CANDIDATE",key,"H ascending",h,"gamma",g,"sqf Sturm",D,v,w,flush=True)
        raise SystemExit
    return D < len(g)-1

def differences(vs):
    c = []
    while vs:
        c.append(vs[0])
        vs = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(vs,vs[1:])]
    return c

def shift(cs,s):
    return [tuple(sum(comb(s,j)*cs[i+j][k] for j in range(min(s,len(cs)-1-i)+1))
                  for k in range(len(cs[0]))) for i in range(len(cs))]

def dots(v,w):
    return sum(a*b for a,b in zip(v,w))

def find_separators(rows,r):
    # All Newton binomials are nonnegative for integer m above the origin.
    # From t=0 toward -infinity look for alternating signs common to both tips.
    D = len(rows[0][0])-1
    if not all(row[0][0]>0 and row[0][-1]>0 and
               all(v[0]>=0 and v[-1]>=0 for v in row) for row in rows):
        return None
    vs = {v for row in rows for v in row if any(v)}
    base = [row[0] for row in rows]
    pts = []
    for e in range(-2*r-4, r+4):
        for k in range(8,16):
            f = Fraction(-k*(1<<max(e,0)),1<<max(-e,0))
            a,b = f.numerator,f.denominator
            w = tuple(a**i*b**(D-i) for i in range(D+1))
            sign = (-1)**(len(pts)+1)
            if all(sign*dots(v,w)>0 for v in base) and all(sign*dots(v,w)>=0 for v in vs):
                pts.append(f)
                if len(pts)==D-1: return pts
    return None

tot = rep = armchecks = 0
bounds = {}
for r in range(7,R+1):
    for p in range(1,r+2):
        n = r+1-p
        rep += check(split[p,n],("natural split",p,n))
        tot += 1
    n = r-1
    original = []
    for tip in (False,True):
        # Any proper flag involves at most n point-label choices before entering J.
        # Therefore every gamma coefficient has degree <=n in m.
        cs = differences([gamma(arm(m,n,tip)) for m in range(2,n+3)])
        for m in (n+3,2*n+5):
            assert shift(cs,m-2)[0] == gamma(arm(m,n,tip))
        original.append(cs)
    for M in (2,3,4,6,8,12,16,24,32,48,64):
        rows = [shift(cs,M-2) for cs in original] if M>2 else original
        pts = find_separators(rows,r)
        if pts is not None: break
    if pts is None:
        bounds[r] = None
        M = 64
    else:
        bounds[r] = M
    for m in sorted(set(range(2,M)) | {M, 256}):
        for tip in (False,True):
            check(arm(m,n,tip),("natural arm",m,n,tip))
            armchecks += 1
    if r in (7,12,20,30,40):
        print("rank",r,"universal-in-m cutoff",bounds[r],"common separators",
              None if pts is None else list(map(str,pts)),flush=True)
        print("full H squarefree Sturm at m=3, [tipless,tipped]:",
              [sturm(arm(3,n,t)) for t in (False,True)],flush=True)
print("natural split gamma Sturm checks",tot,"nonsquarefree gamma",rep)
print("natural arm gamma Sturm checks",armchecks,"universal-in-m cutoffs by rank",bounds)
```
