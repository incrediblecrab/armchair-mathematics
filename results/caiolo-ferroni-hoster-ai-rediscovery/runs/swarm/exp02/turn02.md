```python
from math import comb
from fractions import Fraction
from functools import lru_cache

@lru_cache(None)
def gaussian(q, n, k):
    if k == 0 or k == n:
        return 1
    return gaussian(q, n-1, k-1) + q**k * gaussian(q, n-1, k)

def chain_gamma(d, h, offset, q, m):
    N = q + offset
    G = [(u,j) for u in range(d) for j in range(min(m,d-1-u)+1)] + [(d,0)]
    absmu_top = {(d,0): 1}
    for u,j in G[:-1]:
        signed_sum = sum((-1)**(v-u+k-j) * gaussian(q,d-u,v-u)
                         * comb(m-j,k-j) * q**comb(v-u,2)
                         for v,k in G[:-1] if v >= u and k >= j)
        absmu_top[u,j] = (-1)**(d-u-j+1) * signed_sum
        assert absmu_top[u,j] > 0
    # Interval data: number of choices of a lower flat times |mu(lower,upper)|.
    def geom(A,B):
        u,j = A
        v,k = B
        if A == B:
            return 1
        if v == d:
            return gaussian(q,d,u)*comb(m,j)*absmu_top[A]
        if v < u or k < j:
            return 0
        return gaussian(q,v,u)*comb(k,j)*q**comb(v-u,2)
    def uniform(t,b):
        if t == b:
            return 1
        if b == h:
            return comb(N,t)*comb(N-t-1,h-t-1)
        return comb(b,t)
    gg = {(A,B):geom(A,B) for A in G for B in G}
    uu = {(t,b):uniform(t,b) for b in range(h+1) for t in range(b+1)}
    states = sorted((sum(A)+t,A,t) for A in G for t in range(h+1))
    seen = []
    for rank,B,b in states:
        # Theorem 4.1, grouped by the penultimate flat.
        p = [0]*max(1,rank)
        bottom_mu = (absmu_top[0,0] if B == (d,0) else q**comb(B[0],2))
        p[0] = bottom_mu * (comb(N-1,h-1) if b == h else 1)
        for old,A,t,a in seen:
            if old+2 > rank or t > b:
                continue
            w = gg[A,B]*uu[t,b]
            if w:
                for i,c in enumerate(a):
                    wc = w*c
                    for shift in range(1,rank-old):
                        p[i+shift] += wc
        assert p == p[::-1]
        seen.append((rank,B,b,p))
    r = d+h
    g = []
    for k in range((r-1)//2+1):
        g.append(p[k]-sum(c*comb(r-1-2*i,k-i) for i,c in enumerate(g)))
    return g

def diffs(seq):
    out = []
    while seq:
        out.append(seq[0])
        seq = [b-a for a,b in zip(seq,seq[1:])]
    return out

def cert(table):
    rows = [diffs(row) for row in table]
    coeff = [c for col in zip(*rows) for c in diffs(list(col))]
    return (len(coeff),sum(c<0 for c in coeff),sum(c==0 for c in coeff),
            table[0][0],min(c for c in coeff if c > 0))

for d,h,offset in [(7,2,1),(3,4,4)]:
    D,B = comb(d,2)+h-1,d-1
    n = (d+h-1)//2
    grid = [[chain_gamma(d,h,offset,3+i,j) for j in range(2*B+1)]
            for i in range(2*D+1)]
    print("rank",d+h,"gamma(3,0)",grid[0][0],"gamma(3,3)",grid[0][3])
    print("cert format: number checked, negative, zero, constant, least positive")
    for k in range(n+1):
        t = [[g[k] for g in row[:B+1]] for row in grid[:D+1]]
        print("gamma",k,cert(t))
    for k in range(1,n):
        def strong(K):
            return cert([[g[k]**2-K*g[k-1]*g[k+1] for g in row] for row in grid])
        print("Kurtz k",k,"K=4",strong(4))
        admissible = [K for K in range(4,17) if strong(K)[1] == 0 and strong(K)[3] > 0]
        print("largest integer certified through 16",max(admissible,default=None))
    print(flush=True)
```
