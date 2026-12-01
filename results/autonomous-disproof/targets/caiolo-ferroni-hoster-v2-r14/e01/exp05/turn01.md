```python
from functools import cache
from itertools import product
from math import prod
from sympy import ZZ, QQ
from sympy.polys.rings import ring

def gaussian(q):
    @cache
    def G(n, d):
        if not 0 <= d <= n:
            return 0
        if d == 0 or d == n:
            return 1
        return G(n-1, d) + q**(n-d)*G(n-1, d-1)
    return G

def subflat_counter(q, s):
    G, J = gaussian(q), gaussian(s)
    def count(parent, child):
        # Entries are (left dimension outside common, right outside, common).
        A, B, C = parent
        u, v, k = child
        if u > A or v > B or k > C:
            return 0
        return G(C,k)*G(A,u)*J(B,v)*q**((C-k)*u)*s**((C-k)*v)
    return count

def gamma6(caps, count, topcount, delete=False):
    types = sorted((t for t in product(*(range(min(d,5)+1) for d in caps))
                    if 1 <= sum(t) <= 5 and not (delete and t == (0,0,1))),
                   key=sum)
    flags = {0: 1}
    ending = {}
    for t in types:
        bit = 1 << (sum(t)-1)
        local = {bit: 1}
        for b, fb in ending.items():
            if sum(b) >= sum(t):
                continue
            n = count(t,b)
            if n:
                for mask, a in fb.items():
                    m = mask | bit
                    local[m] = local.get(m,0) + n*a
        ending[t] = local
        n = topcount(t)
        for mask, a in local.items():
            flags[mask] = flags.get(mask,0) + n*a
    beta = [flags.get(m,0) for m in range(32)]
    for bit in (1,2,4,8,16):
        for m in range(32):
            if m & bit:
                beta[m] -= beta[m ^ bit]
    g = [0,0,0]
    for S in range(16):
        if not S & (S << 1):
            g[S.bit_count()] += beta[31 ^ S]
    return tuple(g)

def disc(g):
    a,b,c = g
    return b*b - 4*a*c

def point(q,s,delete):
    top = (2,3,1)
    count = subflat_counter(q,s)
    return gamma6(top,count,lambda t: count(top,t),delete)

R,Q,S = ring("Q,S",ZZ)
for delete in (False,True):
    label = "2-sum" if delete else "parallel"
    g = point(2,2,delete)
    print(label, "at (2,2):", g, "D =", disc(g))
    g = point(Q+2,S+2,delete)
    D = disc(g)
    print(label, "D(2+Q,2+S): bidegree", (D.degree(Q),D.degree(S)),
          "nonzero coefficients", len(D), "negative", sum(c<0 for c in D.values()),
          "least nonzero", min(D.values()), "constant", D.get((0,0),0))

U,T = ring("T",QQ)
for q in (2,3,4,5,7,8,9,16,31,64,256):
    # z=q^h. For each fixed q the following is an identity of polynomials
    # in z, including h=3,4, when infeasible Gaussian factors vanish.
    z = T + q**3
    G = [prod((z-q**j for j in range(d)), start=U.one)
         * QQ(1,prod(q**d-q**j for j in range(d))) for d in range(6)]
    def topcount(t):
        u,v,k = t
        return (G[k]*G[u]*G[v]*z**(u+v))*QQ(1,q**(k*(u+v)))
    g = gamma6((5,5,5),subflat_counter(q,q),topcount)
    D = disc(g)
    c = D.get((0,),0)
    print("common flat q =",q,"D(q^3+T): degree",D.degree(),
          "negative coefficients",sum(a<0 for a in D.values()),
          "constant sign",(1 if c>0 else 0 if c==0 else -1))
    if q in (2,3):
        g3 = tuple(int(p.get((0,),0)) for p in g)
        print("  h=3:",g3,"D =",disc(g3))
```
