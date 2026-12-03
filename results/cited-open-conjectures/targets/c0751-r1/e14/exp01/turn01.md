```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import numpy as np

I = sorted({i*i % 31 for i in range(31)})
A = [1]
for _ in range(31):
    t = A[-1] << 1
    A.append(t ^ (0x25 if t & 32 else 0))
assert A[31] == 1 and len(set(A[:31])) == 31
log = {v: i for i, v in enumerate(A[:31])}
mul = np.zeros((32,32), dtype=np.uint8)
for x in log:
    for y in log:
        mul[x,y] = A[(log[x]+log[y]) % 31]

Q = [[] for _ in range(31)]  # row weight s=2c
for i,j in combinations(range(16), 2):
    s = (I[i]+I[j]) % 31
    r = (16*(I[i]-I[j])) % 31
    d = A[r] ^ A[-r % 31]
    Q[s].append((i,j,A[-2*log[d] % 31]))
assert list(map(len,Q)) == [0]+[4]*30
print("I:", I, "rows s=1,3:", Q[1], Q[3], flush=True)

edges = [[(1<<i)|(1<<j) for i,j,_ in q] for q in Q[1:]]
support = Counter()
for mask in range(1,1<<16):
    if all(sum(mask & e == e for e in row) != 1 for row in edges):
        support[mask.bit_count()] += 1
print("support counts after single-product exclusion:", sorted(support.items()), flush=True)

def monomials(d):
    by_weight = [[] for _ in range(31)]
    for p in combinations_with_replacement(range(16),d):
        by_weight[sum(I[i] for i in p)%31].append(sum(1<<(4*i) for i in p))
    return by_weight

def rank32(M):
    k = 0
    for j in range(M.shape[1]):
        hits = np.flatnonzero(M[k:,j])
        if not len(hits):
            continue
        p = k + int(hits[0])
        if p != k:
            M[[k,p]] = M[[p,k]]
        v = int(M[k,j])
        M[k,j:] = mul[A[-log[v]%31], M[k,j:]]
        h = k+1+np.flatnonzero(M[k+1:,j])
        if len(h):
            M[h,j:] ^= mul[M[h,j,None],M[k,j:][None,:]]
        k += 1
        if k == M.shape[0]:
            break
    return k

orbits = []
for t in range(31):
    if not any(t in o for o in orbits):
        orbits.append(sorted({t*(2**k)%31 for k in range(5)}))
print("doubling orbits:", orbits, flush=True)
for degree in (4,5):
    cols = monomials(degree)
    factors = monomials(degree-2)
    total_rank = 0
    for orbit in orbits:
        t = orbit[0]
        index = {x:k for k,x in enumerate(cols[t])}
        n = len(index)
        lengths = [len(factors[(t-s)%31]) for s in range(1,31)]
        M = np.zeros((sum(lengths),n), dtype=np.uint8)
        k = 0
        for s in range(1,31):
            for f in factors[(t-s)%31]:
                for i,j,a in Q[s]:
                    M[k,index[f+(1<<(4*i))+(1<<(4*j))]] = a
                k += 1
        rank = rank32(M)
        pure = sum(degree*i%31 == t for i in I)
        print("degree,weight,rows,cols,rank,mixed codimension:",
              degree,t,k,n,rank,n-pure-rank,flush=True)
        total_rank += len(orbit)*rank
    print("degree,total rank,all mixed monomials:",
          degree,total_rank,sum(map(len,cols))-16,flush=True)
```
