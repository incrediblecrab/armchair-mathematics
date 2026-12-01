```python
from math import comb, factorial
from functools import lru_cache
import sympy as sp
from sympy.polys.rings import ring
from sympy.polys.domains import QQ

R, Y, M = ring("Y,M", QQ)
q = Y + 3
zero, one = R.zero, R.one

@lru_cache(None)
def gaussian(n, k):
    if k == 0 or k == n:
        return one
    return gaussian(n-1, k-1) + q**k * gaussian(n-1, k)

def choose(T, k):
    p = one
    for i in range(k):
        p = p * (T-i)
    return p.mul_ground(QQ(1, factorial(k)))

def symbolic_gamma(d, h, offset):
    r = d+h
    levels = [[] for _ in range(r+1)]
    for u,j in [(u,j) for u in range(d) for j in range(d-u)] + [(d,0)]:
        for t in range(h+1):
            levels[u+j+t].append((u,j,t))
    gm = [choose(M,j) for j in range(d)]
    un = [choose(q+offset,t) for t in range(h)]

    # Number of lower flats of type A inside a fixed flat of type B.
    def lower(A, B):
        u,j,t = A
        v,k,b = B
        if t > b:
            return zero
        if v == d:
            g = one if u == d else gaussian(d,u)*gm[j]
        elif u > v or j > k:
            return zero
        else:
            g = gaussian(v,u)*comb(k,j)
        if b == h:
            return g if t == h else g*un[t]
        return g*comb(b,t)

    edges = {(a,b): [[(i,w) for i,A in enumerate(levels[a]) if (w:=lower(A,B))]
                     for B in levels[b]] for b in range(1,r+1) for a in range(b)}
    full = 2**(r-1)-1
    dp, f = [[one]], [one]
    for mask in range(1,full+1):
        b = mask.bit_length()
        prev = mask ^ (1 << (b-1))
        row = [sum((w*dp[prev][i] for i,w in src),zero)
               for src in edges[prev.bit_length(),b]]
        dp.append(row)
        f.append(sum((row[i]*w for i,w in edges[b,r][0]),zero))
    for j in range(r-1):
        for mask in range(full+1):
            if mask & (1<<j):
                f[mask] = f[mask] - f[mask ^ (1<<j)]
    return [sum((f[full ^ S] for S in range(1<<(r-2))
                 if S.bit_count() == k and not (S & (S<<1))),zero)
            for k in range((r-1)//2+1)]

C = sp.Symbol("C")
for d,h,offset in [(7,2,1),(3,4,4)]:
    g = symbolic_gamma(d,h,offset)
    print("rank",d+h,"direct symbolic flag count in QQ[q-3,m]",flush=True)
    for label,seq in [("gamma",g),("Kurtz",[g[i]**2-4*g[i-1]*g[i+1] for i in range(1,len(g)-1)])]:
        for i,p in enumerate(seq):
            neg = [(e,c) for e,c in p.items() if c<0]
            print(label,i+int(label=="Kurtz"),"degrees",p.degree(0),p.degree(1),
                  "positive",sum(c>0 for c in p.values()),"negative",len(neg),
                  "constant",p.get((0,0),0),"first negative",neg[:1],flush=True)
    if d == 7:
        for s in [0,1,2]:
            leads=[]
            for p in g:
                degree=max(i+s*j for i,j in p)
                L=sum(QQ.to_sympy(v)*C**j for (i,j),v in p.items() if i+s*j==degree)
                leads.append((degree,sp.factor(L)))
            print("m=C*q^%d exact q-degree and leading coefficient:"%s,leads,flush=True)
```
