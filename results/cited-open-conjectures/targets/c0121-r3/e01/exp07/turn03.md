```python
from collections import Counter
from itertools import product
from math import comb, factorial
import numpy as np

def W_table(m):
    N = sum(m)
    U = [m[i]+m[i-1] for i in range(3)]
    w = np.zeros(tuple(x+1 for x in U), dtype=np.int64 if 3**N < 2**63 else object)
    w[0,0,0] = 1
    for i, count in enumerate(m):
        for _ in range(count):
            out = w.copy()
            for axes in [(i,), (i,(i+1)%3)]:
                dst = tuple(slice(1,None) if j in axes else slice(None) for j in range(3))
                src = tuple(slice(None,-1) if j in axes else slice(None) for j in range(3))
                out[dst] += w[src]
            w = out
    assert int(w.sum()) == 3**N
    return w

def ferrers_line(m,k):
    # z0=Y1/Y0, z1=Y2/Y1, z2=x*Y0/Y2.  After multiplying by Y^m,
    # row i may choose any column class j; precisely the choices j<i carry x.
    # Label the k_j columns of each class. H(x) counts permutations by hits.
    N = sum(m)
    if not N:
        return 0,[1]
    heights = [0]*m[0] + [k[0]]*m[1] + [k[0]+k[1]]*m[2]
    c = Counter(b-i for i,b in enumerate(heights))
    A,B = min(c),max(c)
    assert A<=1 and B>=0 and set(c)==set(range(A,B+1))
    # Reverse hit polynomial R=x^N H(1/x) is the numerator of
    # sum_{s>=0} prod_i(s+b_i-i) x^s, i zero-based, denominator (1-x)^(N+1).
    # Process one factor for each a=A,...,B together, then process repeats.
    n = B-A+1
    r = 1-A
    p = [factorial(n)]  # current numerator is x^r p(x)
    for a in range(A,B+1):
        for _ in range(c[a]-1):
            b = a+r
            d = len(p)-1
            assert b>0 and n+1-b-d>0
            new = [0]*(d+2)
            for j,h in enumerate(p):
                new[j] += (b+j)*h
                new[j+1] += (n+1-b-j)*h
            p = new
            n += 1
    assert n==N
    scale = factorial(k[0])*factorial(k[1])*factorial(k[2])
    assert all(x%scale==0 for x in p)
    return N-r-len(p)+1,[x//scale for x in reversed(p)]  # indexed by u2

stats = Counter()
cases = set(product(range(7),repeat=3))
for m in [(0,9,28),(1,1,40),(1,5,25),(2,9,24),(5,11,20),
          (10,10,10),(16,16,16),(22,22,22)]:
    cases.update(m[i:]+m[:i] for i in range(3))
for m in sorted(cases,key=lambda m:(sum(m),m)):
    w = W_table(m)
    N = sum(m)
    total = 0
    for k0 in range(N+1):
        for k1 in range(N+1-k0):
            k = (k0,k1,N-k0-k1)
            lo,p = ferrers_line(m,k)
            d1,d2 = m[1]-k1,k0-m[0]
            for u2,val in enumerate(p,lo):
                t = u2-d2
                assert all(0<=j<n for j,n in zip((t,t+d1,u2),w.shape))
                assert int(w[t,t+d1,u2])==val>0
            assert all(y*y>=x*z for x,y,z in zip(p,p[1:],p[2:]))
            total += sum(p)
            stats["nonempty_diagonals"] += 1
            stats["positive_entries_compared"] += len(p)
    assert total==3**N  # hence no omitted positive entries
    stats["monomials"] += 1
print("Ferrers hit-polynomial recurrence vs independent W multiplication:",dict(stats))
for m,k in [((1,1,1),(1,1,1)),((6,6,6),(6,6,6)),((2,9,24),(11,6,18))]:
    lo,p = ferrers_line(m,k)
    print("m,k =",m,k,"first u2 =",lo,"W diagonal =",p)
```
