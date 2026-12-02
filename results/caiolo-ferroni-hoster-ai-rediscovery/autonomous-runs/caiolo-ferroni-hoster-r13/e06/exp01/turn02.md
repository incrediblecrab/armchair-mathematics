```python
from itertools import product
from math import comb, gcd
from functools import reduce
from collections import Counter
from time import monotonic

def prim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    d = reduce(gcd, p, 0)
    return tuple(c//d for c in p)

def sturm_counts(p):
    a = prim(p)
    b = prim([i*a[i] for i in range(1,len(a))])
    seq = [a]
    while b:
        seq.append(b)
        h = b if b[-1] > 0 else tuple(-c for c in b)
        t = a
        while len(t) >= len(h):
            k = len(t)-len(h)
            d = gcd(t[-1],h[-1])
            m, n = h[-1]//d, t[-1]//d
            t = prim([m*v - (n*h[j-k] if j >= k else 0)
                      for j,v in enumerate(t)])
        a,b = b,tuple(-v for v in t)
    def V(s):
        s = [v > 0 for v in s if v]
        return sum(i != j for i,j in zip(s,s[1:]))
    return len(p)-len(seq[-1]), V([f[-1]*(-1)**(len(f)-1) for f in seq]), V([f[0] for f in seq])

def gamma_sweep(q, lim=(8,8,8), e=(1,2,4), rmax=18):
    tables = []
    for a,h in zip(lim,e):
        Q = q**h
        B = [[1]]
        for n in range(1,a+1):
            t = B[-1]
            B.append([1]+[t[k-1]+Q**k*t[k] for k in range(1,n)]+[1])
        tables.append(B)
    L = [tuple((-1)**i*comb(d-i,i) for i in range(d//2+1)) for d in range(rmax+1)]
    def convolution(rows,n,offset):
        ans = [0]*((n-offset)//2+1)
        for k in range(n):
            d = n-k
            for j,b in enumerate(L[d-offset]):
                b = b if d%2 else -b
                for i,c in enumerate(rows[k]):
                    ans[i+j] += b*c
        return tuple(ans)
    F = {(0,0,0):(1,)}
    for a,b,c in product(*(range(v+1) for v in lim)):
        v = (a,b,c)
        n = a+b+c
        target = min(v)>=3 and len(set(v))==3
        if n==0 or (n>=rmax and not target):
            continue
        rows = [[0]*(k//2+1) for k in range(min(n,rmax))]
        for i,bi in enumerate(tables[0][a]):
            for j,bj in enumerate(tables[1][b]):
                u = bi*bj
                for k,bk in enumerate(tables[2][c]):
                    if i+j+k >= len(rows):
                        break
                    m = u*bk
                    row = rows[i+j+k]
                    for s,x in enumerate(F[i,j,k]):
                        row[s] += m*x
        if n<rmax:
            F[v] = convolution(rows,n,0)
        if target:
            for r in range(9,min(n,rmax)+1):
                yield v,r,convolution(rows,r,1)

t = monotonic()
hist = Counter()
for a,r,g in gamma_sweep(2):
    if (a,r)==((3,4,5),9):
        print("checkpoint",a,r,"gamma ascending",g,"Sturm",sturm_counts(g),flush=True)
    ans = sturm_counts(g)
    hist[r,ans] += 1
    if ans != ((r-1)//2,(r-1)//2,0) or min(g)<=0:
        print("exception",a,r,g,ans,flush=True)
        break
print("q=2 rank/(square-free degree,V(-inf),V(0))/count",sorted(hist.items()),
      "total",sum(hist.values()),"seconds",round(monotonic()-t,2),flush=True)
```
