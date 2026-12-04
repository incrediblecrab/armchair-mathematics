```python
from itertools import combinations, product
from fractions import Fraction
from functools import lru_cache
from math import floor, sqrt
import numpy as np
from scipy.linalg import eigvalsh

D, E = 1 << 44, 1 << 72

def variations(values):
    last, count = 1, 0
    for v in values:
        if v:
            s = 1 if v > 0 else -1
            count += s != last
            last = s
    return count

@lru_cache(maxsize=16384)
def link(m, L):
    # At x=m/D return (u,v,w) with t_L=v/u, b_L=w/u and u>0.
    prev, cur = 0, 1
    for j in range(1, L):
        prev, cur = cur, m*cur - D*D*prev
    return cur, D*prev, D**(L-1)

def four_count(m, ks, ls):
    a, b, c, d = ks
    (u,v,w), (U,V,W), (s,t,h) = (link(m,L) for L in ls)
    M, H, J = m*m, D*D, m*D
    # Multiply each Schur row by mD times its incident link denominators.
    A = (M-a*H)*u - J*v
    B = (M-b*H)*u*U - J*(v*U+V*u)
    C = (M-c*H)*U*s - J*(V*s+t*U)
    F = (M-d*H)*s - J*t
    p2 = B*A - (J*w)**2*U
    p3 = C*p2 - (J*W)**2*u*s*A
    p4 = F*p3 - (J*h)**2*U*p2
    return variations((A,p2,p3,p4))

def bisect_rank(count, rank, lo, hi):
    while hi-lo > 1:
        m = (lo+hi)//2
        if count(m) >= rank:
            lo = m
        else:
            hi = m
    return lo

def four_cells(ks, ls):
    spine = 1+sum(ls)
    mat = np.zeros((spine+4, spine+4))
    i = np.arange(spine-1)
    mat[i,i+1] = mat[i+1,i] = 1
    for i, (hub,k) in enumerate(zip((0,ls[0],sum(ls[:2]),spine-1),ks)):
        mat[hub,spine+i] = mat[spine+i,hub] = sqrt(k)
    # Floating point only proposes cells; each endpoint is checked by exact inertia.
    guesses = eigvalsh(mat, subset_by_index=(spine+2,spine+3), check_finite=False)
    count = lambda m: four_count(m,ks,ls)
    result = []
    for rank, guess in enumerate(guesses[::-1],1):
        m = floor(float(guess)*D)
        if not (2*D <= m < 8*D and count(m) >= rank and count(m+1) < rank):
            assert count(2*D) >= rank and count(8*D) < rank
            m = bisect_rank(count,rank,2*D,8*D)
        result.append(m)
    return tuple(result)

def comet_cells(n,k):
    ell = n-2*k
    edges = [1]*(ell-1)
    if k:
        edges = [k]+edges+[k]
    coeff = [w*E*E for w in edges]
    def count(m):
        # The nonzero spectrum is that of the leaf-aggregated weighted path.
        p,q = 1,m
        seq = [q]
        for c in coeff:
            p,q = q,m*q-c*p
            seq.append(q)
        return variations(seq)
    assert count(0) >= 2 and count(8*E) == 0
    return tuple(bisect_rank(count,r,0,8*E) for r in (1,2))

def gap(cells):
    a,b = cells
    return a-b-1,a-b+1

ends = list(product(range(4,8),range(4,8),range(1,4)))
trees = []
for (a,b,l),(d,c,r) in combinations(ends,2):
    for mid in range(4,19):
        ks, ls = (a,b,c,d),(l,mid,r)
        n = 1+sum(ks)+sum(ls)
        if n >= 24:
            trees.append((n,ks,ls))

orders = sorted({n for n,_,_ in trees})
best_comet = {}
for n in orders:
    opts = []
    for k in range((n-2)//2+1):
        cells = comet_cells(n,k)
        lo,hi = gap(cells)
        opts.append((lo,hi,k,cells))
    opts.sort()
    assert opts[0][0] > 0 and opts[0][1] < opts[1][0], (n,opts[:2])
    best_comet[n] = opts[0]

records = []
for n,ks,ls in trees:
    cells = four_cells(ks,ls)
    lo,hi = gap(cells)
    cl,ch,k,cc = best_comet[n]
    assert lo > 0
    records.append((Fraction(lo*E,D*ch),Fraction(hi*E,D*cl),n,ks,ls,cells))
records.sort()

print("orbits, oriented tuples, represented orders:",len(records),2*len(records),orders)
for low,high,n,ks,ls,cells in records[:4]:
    print("n, leaves, lengths, chain root floors at 2^44:",n,ks,ls,cells)
    print("chain gap units:",gap(cells),"comet (gap bounds at 2^72, k, root floors):",best_comet[n])
    print("ratio strictly between:",low,high," decimal:",float(low),float(high))
print("winner upper < every other lower:",records[0][1] < records[1][0])
print("floor of smallest certified lower ratio by middle length:",
      [(L,min(x[0] for x in records if x[4][1]==L)//1) for L in range(4,19)])
```
