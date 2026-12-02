```python
from math import comb
from fractions import Fraction
from functools import cache

def rank(a, b):
    return min(3, min(a, 2) + b)

@cache
def cyclic(a, b):
    k = rank(a, b)
    return (not a or rank(a-1, b) == k) and (not b or rank(a, b-1) == k)

@cache
def H(a, b):
    k = rank(a, b)
    if a and rank(a-1, b) < k:
        return H(a-1, b)
    if b and rank(a, b-1) < k:
        return H(a, b-1)
    if not a+b:
        return (1,)
    r = a+b-k
    diff = [0]*(r+2)
    for i in range(a+1):
        for j in range(b+1):
            if (i,j) == (a,b) or not cyclic(i,j):
                continue
            u = r-i-j+rank(i,j)
            c = (-1 if u%2 == 0 else 1)*comb(a,i)*comb(b,j)
            for e,v in enumerate(H(i,j)):
                diff[e] += c*v
                diff[e+u+1] -= c*v
    p, v = [], 0
    for z in diff[:r+1]:
        v += z
        p.append(v)
    p[r] += (-1)**r
    assert p.pop() == 0 and p == p[::-1]
    return tuple(p)

def gamma(p):
    m = len(p)-1
    g = []
    for k in range(m//2+1):
        g.append(p[k]-sum(v*comb(m-2*j,k-j) for j,v in enumerate(g)))
    return tuple(g)

def corners(n):
    P = {s:gamma(H(s,n-s)) for s in range(2,n)}
    p = P[2]
    N = comb(n,2)
    B = lambda s: comb(s,2)
    for s,v in P.items():
        # At s=n-1 the outside coloop becomes a dual loop. Its deletion
        # leaves U(n-3,n-1), whose lattice has nonzero Mobius invariant.
        expected = comb(n-2,2) if s == n-1 else comb(n-1,3)-comb(s,3)
        assert v[0] == expected, (n,s,v[0],expected)
    Q = {s:tuple(B(s)*v+N*(w-v) for v,w in zip(p,P[s])) for s in P}
    R = {(m,s):tuple(B(s)*z+(N-B(m))*(w-v)
                     for z,w,v in zip(P[m],P[s],p))
         for m in P for s in range(2,min(m,n-m+1)+1)}
    return P,Q,R

def weights(t,d):
    a,b = t.as_integer_ratio()
    return tuple(a**i*b**(d-i) for i in range(d+1))

def dot(p,w):
    return sum(a*b for a,b in zip(p,w))

def separators(polys,n):
    polys = list(dict.fromkeys(polys))
    d = len(polys[0])-1
    if any(p[0] <= 0 or p[-1] <= 0 for p in polys):
        return None
    pts, want = [Fraction(0)], -1
    for e in range(-2*n-8,n+8):
        scale = Fraction(2)**e
        for k in range(8,16):
            t = -scale*k/8
            w = weights(t,d)
            if all(want*dot(p,w)>0 for p in polys):
                pts.append(t)
                want = -want
                if len(pts) == d:
                    return pts
    return None

for n in range(12,41):
    P,Q,R = corners(n)
    bad = [s for s,q in Q.items() if q[0] <= 0 or q[-1] <= 0]
    short = separators([Q[s] for s in range(2,n-2)], n)
    joint = separators(R.values(), n)
    missed = []
    if joint is None:
        for m in P:
            if separators([q for (l,s),q in R.items() if l == m], n) is None:
                missed.append(m)
    print("n",n,"bad Q endpoints",bad,"Q through n-3",bool(short),
          "conditioned corners",len(R),"joint",bool(joint),
          "unresolved strata",missed,flush=True)
    if n in (12,24,40) and joint:
        print("common t (then -infinity):",*[str(t) for t in joint])
    if n == 12:
        print("P_s ascending:",P)
        print("bad Q_s constants (unscaled):",
              [(s,str(Fraction(Q[s][0],comb(s,2)))) for s in bad])
        if joint:
            d = len(joint)
            margins = [min(Fraction((-1)**j*dot(q,weights(t,d)),comb(s,2))
                           for (m,s),q in R.items()) for j,t in enumerate(joint)]
            print("conditioned signed cleared minima:",*[str(x) for x in margins],
                  "min leading:",min(Fraction(q[-1],comb(s,2)) for (m,s),q in R.items()))
```
