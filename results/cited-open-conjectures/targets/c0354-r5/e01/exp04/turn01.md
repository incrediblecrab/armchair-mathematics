```python
from functools import cache
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb
import numpy as np

@cache
def credits(v):
    L = v + 1
    h = L // 2
    rows = []
    for mask in range(1 << h):
        left = [-sum((mask >> b) & 1 for b in range(k, h)) for k in range(h + 1)]
        rows.append(left + [-left[L-k] for k in range(h+1, L+1)])
    return np.array(rows, dtype=np.int64)

@cache
def tails(m):
    return np.array([sum(comb(m,k) for k in range(h,m+1)) for h in range(m+2)],
                    dtype=np.int64)

def low(m,k):
    return sum(comb(m,i) for i in range(k+1))

@cache
def grid(u,v):
    i,j,e = np.indices((u+1,v+1,2)).reshape(3,-1)
    return (i,j,e,np.array([comb(u,int(k)) for k in i], dtype=np.int64),
            np.array([comb(v,int(k)) for k in j], dtype=np.int64))

def sizes(p,q,r,s,u,v):
    x,y = p+2*r,q+2*s
    i,j,e,ci,cj = grid(u,v)
    f,g = credits(v),credits(u)
    a = tails(x-u)[np.clip(p+r-i-f[:,j+e],0,x-u+1)] * ci
    b = tails(y-v)[np.clip(q+s-v+j-g[:,u-i+1-e],0,y-v+1)] * cj
    return a @ b.T

# Independent check of both the count and the two pairwise conditions.
p,q,r,s,u,v = 2,3,1,1,3,2
x,y = p+2*r,q+2*s
n = x+y+1
f,g = credits(v)[-1],credits(u)[-1]
F = []
for k in range(1<<n):
    a,b,e = k & ((1<<x)-1), (k>>x) & ((1<<y)-1), k>>(x+y)
    i,j = (a & ((1<<u)-1)).bit_count(), (b & ((1<<v)-1)).bit_count()
    if a.bit_count() >= p+r-f[j+e] and y-b.bit_count() >= q+s-g[u-i+1-e]:
        F.append(k)
assert len(F) == sizes(p,q,r,s,u,v)[-1,-1]
print("explicit check: n, size, min intersection, min common omissions:",
      n,len(F),min((a&b).bit_count() for a in F for b in F),
      n-max((a|b).bit_count() for a in F for b in F))

params = (2,3,4,6,9,12)
D = (2,5,8,10,14,18)
tested = paired = ties = wins = splits = 0
best = None
examples = {}
for p,q in combinations_with_replacement(params,2):
    for d in D:
        n = p+q+2*d+1
        products = [2*low(p+2*r,r)*low(q+2*(d-r),d-r) for r in range(d+1)]
        B = max(products)
        for r,base in enumerate(products):
            if base != B:
                continue
            splits += 1
            s = d-r
            for u in range(min(7,p+2*r)+1):
                for v in range(min(7,q+2*s)+1):
                    C = sizes(p,q,r,s,u,v)
                    assert int(C[0,0]) == B
                    tested += C.size
                    wins += int(np.count_nonzero(C>B))
                    A = C[1:,1:]
                    if not A.size:
                        continue
                    paired += A.size
                    ties += int(np.count_nonzero(A==B))
                    a,b = np.unravel_index(A.argmax(),A.shape)
                    N = int(A[a,b])
                    rec = (Fraction(N,B),(n,p,q,r,s,u,v),
                           credits(v)[1+a].tolist(),credits(u)[1+b].tolist(),
                           N,B,N-B,int(C[1+a,0]),int(C[0,1+b]))
                    if best is None or rec[0] > best[0]:
                        best = rec
                    if (p,q,d) in ((2,2,2),(2,2,18),(2,12,14),(6,9,10),(12,12,18)):
                        key = (p,q,d)
                        if key not in examples or N > examples[key][4]:
                            examples[key] = rec
                    if N > B:
                        print("COUNTEREXAMPLE:",rec,flush=True)
                        raise SystemExit
print("optimal splits, all tuples, both nonzero, both-nonzero ties, all wins:",
      splits,tested,paired,ties,wins)
print("records: N/B, (n,p,q,r,s,u,v), f, g, N, B, N-B, N(f,0), N(0,g)")
print("closest both nonzero:",best)
for k,rec in examples.items():
    print(k,rec)
```
