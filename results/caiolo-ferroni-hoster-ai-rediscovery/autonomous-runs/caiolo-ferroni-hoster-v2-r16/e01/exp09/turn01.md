```python
from functools import cache
from itertools import product
from math import comb

# Rank six: C(z)=g0+g1*z+g2*z^2, H*(x)=(1+x)^5 C(x/(1+x)^2).
@cache
def columns(q):
    r = 6
    G = [[int(j == 0) for j in range(r+1)] for n in range(r+1)]
    for n in range(1, r+1):
        for j in range(1, n+1):
            G[n][j] = G[n-1][j-1] + q**j * G[n-1][j]
    cols = []
    for k in range(6):
        f = [int(k == 0)]  # empty flag counted only in the undeleted column
        for mask in range(1, 32):
            ranks = [j for j in range(1, 6) if mask & (1 << (j-1))]
            a = G[r-k][ranks[0]]
            for i,j in zip(ranks, ranks[1:]):
                a *= G[r-i][j-i]
            f.append(a)
        for i in range(5):  # flag f -> flag h
            b = 1 << i
            for m in range(32):
                if m & b:
                    f[m] -= f[m ^ b]
        g = [0]*3
        for s in range(16):  # stable subsets of [4], complemented in [5]
            if not (s & (s << 1)):
                g[s.bit_count()] += f[31 ^ s]
        cols.append(g)
    return cols

def pencil(a):
    return [1, -a, a-1] if a else [1]

def gamma(q, family, sizes):
    if family == "evaluation":
        m, = sizes
        w = [(-1)**k * comb(m,k) for k in range(6)]
    else:
        u,v = map(pencil, sizes)
        w = [0]*(len(u)+len(v)-1)
        for i,a in enumerate(u):
            for j,b in enumerate(v):
                w[i+j] += a*b
    return tuple(sum(a*b[j] for a,b in zip(w,columns(q))) for j in range(3))

def pars(case, t):
    if case == "evaluation":
        m,s = t
        return m+s+1, "evaluation", (m,)
    if case == "one pencil":
        u,s = t
        return u+s+2, "pencil", (u+1,0)
    u,v,s = t
    return u+v+s+3, "pencil", (u+1,v+1)

def indices(n, d):
    if not n:
        yield ()
    else:
        for i in range(d+1):
            for tail in indices(n-1,d-i):
                yield (i,)+tail

# In the shifted coordinates, a codimension-k term loses k*j Gaussian
# degrees at smallest rank j>=1, while its weight has degree at most k.
# Omitting i stable ranks loses at least i degrees from the full flag.
# Thus deg(g_i)<=15-i and total degree of Delta is at most 28.
for case,n in [("evaluation",2), ("one pencil",2), ("two pencils",3)]:
    A = {}
    for t in indices(n,28):
        q,family,sizes = pars(case,t)
        a,b,c = gamma(q,family,sizes)
        A[t] = b*b-4*a*c
    # Change to the product binomial basis: coefficient at t is the
    # corresponding mixed forward difference at the origin.
    for j in range(n):
        B = {}
        for t in A:
            base = t[:j]
            tail = t[j+1:]
            k = t[j]
            B[t] = sum((-1)**(k-i)*comb(k,i)*A[base+(i,)+tail]
                       for i in range(k+1))
        A = B
    neg = [(t,c) for t,c in A.items() if c<0]
    pos = [c for c in A.values() if c>0]
    print(case, "Newton (+,0,-):", (len(pos),len(A)-len(pos)-len(neg),len(neg)),
          "constant:", A[(0,)*n], "min positive:", min(pos,default=None),
          "first negative:", neg[:2])
    for t in [(2,)*n, (7,)+(0,)*(n-1)]:
        q,family,sizes = pars(case,t)
        g = gamma(q,family,sizes)
        assert sum(c*__import__("math").prod(comb(x,i) for x,i in zip(t,k))
                   for k,c in A.items() if all(i<=x for i,x in zip(k,t))) == g[1]**2-4*g[0]*g[2]

for q,family,sizes in [(2,"pencil",(1,0)),(5,"pencil",(2,2)),(7,"evaluation",(6,))]:
    a,b,c = gamma(q,family,sizes)
    print("example", q,family,sizes, "gamma",(a,b,c),"Delta",b*b-4*a*c)
```
