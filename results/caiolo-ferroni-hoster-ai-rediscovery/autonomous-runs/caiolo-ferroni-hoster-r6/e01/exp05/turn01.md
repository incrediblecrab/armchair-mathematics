```python
from functools import cache
from math import factorial
from sympy.polys.rings import ring
from sympy import QQ

R, u, v = ring("u,v", QQ)
one, zero = R.one, R.zero

@cache
def gaussian(a, i, Q):
    if i < 0 or i > a:
        return zero
    if i == 0 or i == a:
        return one
    return gaussian(a-1, i-1, Q) + Q**i * gaussian(a-1, i, Q)

def pg_count(a, e, i, f, Q):
    if f > e or i > a:
        return zero
    if not e:
        return gaussian(a, i, Q)
    if f:
        return gaussian(a-1, i-1, Q)
    return Q**i * gaussian(a-1, i, Q)

def uniform_count(b, e, j, f, n):
    if f > e or j > b:
        return zero
    if j == 4:
        return one  # Both are the full uniform flat.
    N = n-e if b == 4 else b-e
    h = j-f
    p = one
    for t in range(h):
        p *= N-t
    return p * QQ(1, factorial(h))

def compute(A, B, uniform):
    q = 2+u
    second = (5 if uniform else 2)+v
    top = (A, B, 1)
    r = A+B-1
    def rk(T):
        a,b,e = T
        return a+b-e
    types = [(a,b,e) for e in (0,1)
             for a in range(e,A+e) for b in range(e,B+e)
             if uniform or (a,b,e) != (1,1,1)]
    sub = {}
    for T in types:
        a,b,e = T
        for L in types:
            i,j,f = L
            if rk(L) >= rk(T):
                continue
            m = pg_count(a,e,i,f,q)
            if m:
                m *= (uniform_count(b,e,j,f,second) if uniform
                      else pg_count(b,e,j,f,second))
            if m:
                sub.setdefault((T,rk(L)), []).append((L,m))

    @cache
    def flags(T, mask):
        if not mask:
            return one
        h = mask.bit_length()
        rest = mask ^ (1 << (h-1))
        return sum((m*flags(L,rest) for L,m in sub.get((T,h), ())), zero)

    full = (1 << (r-1))-1
    beta = [flags(top, mask) for mask in range(full+1)]
    for bit in (1 << i for i in range(r-1)):
        for mask in range(full+1):
            if mask & bit:
                beta[mask] = beta[mask] - beta[mask ^ bit]
    g = [zero for _ in range((r-1)//2+1)]
    for S in range(1 << (r-2)):
        if not (S & (S << 1)):
            j = S.bit_count()
            g[j] = g[j] + beta[full ^ S]  # Theorem 4.9: complement, not S.
    return len(types), g

def discriminant(g):
    a,b,c = g[:3]
    if len(g) == 3:
        return b*b-4*a*c
    d = g[3]
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def at(p,x,y):
    return sum(c*x**i*y**j for (i,j),c in p.items())

def summary(p):
    return dict(bidegree=(max(i for i,j in p), max(j for i,j in p)),
                terms=len(p), negative=sum(c<0 for c in p.values()),
                minimum=str(min(p.values())), constant=str(p.get((0,0),0)),
                at_1_1=str(sum(p.values())))

orders = [2,3,4,5,7,8,9,11,13,16,19,23,27,32,49,64,125,256,1024,65536]
for name,A,B,uniform in [("PG2 +2 PG3",3,4,False),
                         ("PG2 +2 PG4",3,5,False),
                         ("P(PG3,U4n)",4,4,True)]:
    nt,g = compute(A,B,uniform)
    D = discriminant(g)
    print(name, "types", nt, "gamma at base", [str(at(p,0,0)) for p in g])
    print("shifted gamma negative coefficient counts",
          [sum(c<0 for c in p.values()) for p in g])
    print("shifted discriminant", summary(D), flush=True)
    if any(c<0 for c in D.values()):
        ys = list(range(5,101))+[128,256,1024,65536,10**9] if uniform else orders
        bad = []
        for q in orders:
            for t in ys:
                x,y = q-2,t-(5 if uniform else 2)
                vals = [at(p,x,y) for p in g]
                dv = discriminant(vals)
                if dv <= 0:
                    bad.append((q,t,list(map(str,vals)),str(dv)))
        print("grid size", len(orders)*len(ys), "nonpositive discriminants",
              len(bad), "first", bad[:1], flush=True)
```
