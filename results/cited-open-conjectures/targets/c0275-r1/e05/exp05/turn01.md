```python
from itertools import combinations
from functools import reduce
from operator import or_
from collections import Counter
from math import prod

seed = "+++++++++++++---------++----++++++--+---+--++------+---++++++---+------+++---+++++++"
triples = list(combinations(range(1, 10), 3))
assert len(seed) == len(triples)
table = dict(zip(triples, (1 if c == "+" else -1 for c in seed)))
labels = tuple(range(1, 14))
g = 13
rep = {i: {10: 1, 11: 2, 12: 2}.get(i, i) for i in labels}

def parity(seq):
    return (-1)**sum(x > y for x, y in combinations(seq, 2))

def old(a, b, c):
    seq = (rep[a], rep[b], rep[c])
    return parity(seq) * table.get(tuple(sorted(seq)), 0)

def chi(a, b, c):
    seq = (a, b, c)
    if g not in seq:
        return old(*seq)
    if len(set(seq)) < 3:
        return 0
    i, j, _ = sorted(seq)
    return parity(seq) * next((v for k in (1, 2, 3) if (v := old(i, j, k))), 0)

for a in labels:
    for b, c, d, e in combinations((i for i in labels if i != a), 4):
        signs = {chi(a,b,c)*chi(a,d,e), -chi(a,b,d)*chi(a,c,e), chi(a,b,e)*chi(a,c,d)} - {0}
        assert not signs or signs == {-1, 1}, (a,b,c,d,e)

bit = {i: 1 << (i-1) for i in labels}
full = (1 << 13) - 1
I = full ^ bit[g]
def ids(mask):
    return tuple(i for i in labels if mask & bit[i])

# The primal simplification is uniform of rank 3, including the free extension g.
assert all(bool(chi(*T)) == (len({rep[i] for i in T}) == 3)
           for T in combinations(labels, 3))
rp = [min(3, len({rep[i] for i in ids(A)})) for A in range(full+1)]
rd = [A.bit_count() + rp[full ^ A] - 3 for A in range(full+1)]
r = rd[full] - 1
assert all(rd[bit[i] | bit[j]] == 2 for i,j in combinations(labels, 2))

# Signed primal circuits = dual cocircuits. A (positive mask, support)
# pair identifies a sign vector; every circuit occurs in a basis plus one element.
cc = set()
for T in combinations(labels, 4):
    v = [(-1)**j * chi(*(T[:j]+T[j+1:])) for j in range(4)]
    s = sum(bit[i] for i,x in zip(T,v) if x)
    if s:
        p = sum(bit[i] for i,x in zip(T,v) if x > 0)
        cc.update(((p,s), (s ^ p,s)))
feasible_cc = [(p,s) for p,s in cc if p & bit[g]]
infinity_cc = [(p,s) for p,s in cc if not s & bit[g]]
assert all(rd[full ^ s] == (full ^ s).bit_count() == r for p,s in feasible_cc)

# A full sign vector is a tope iff its conformal cocircuits cover it.
# An infinity face exists below it iff an infinity cocircuit does.
B, faces = [], []
ntopes = 0
for mask in range(I+1):
    P = mask | bit[g]
    finite = [s for p,s in feasible_cc if not ((P ^ p) & s)]
    infinite = [s for p,s in infinity_cc if not ((P ^ p) & s)]
    if reduce(or_, finite + infinite, 0) != full:
        continue
    ntopes += 1
    if infinite:
        continue
    B.append(P)
    supports = {0}
    for s in finite:
        supports |= {u | s for u in supports}
    supports.remove(0)
    faces.append(supports)
print("affine dimension, feasible vertices, feasible topes, bounded topes:",
      r, len(feasible_cc), ntopes, len(B))
print("bounded tope positive masks (without g):", [P & I for P in B])
dims = [r - rd[full ^ s] for s in range(full+1)]
distinct = {(s, P & s) for P,ss in zip(B,faces) for s in ss}
print("distinct bounded-chamber faces by dimension:",
      sorted(Counter(dims[s] for s,p in distinct).items()))

# Deduplicated support unions are exactly the nonzero faces below P.
# Such a face is also below Q iff P and Q agree on that support.
pmod = 11
S = [[pow(-2, (P ^ Q).bit_count(), pmod) *
      sum(pow(3, dims[s], pmod) for s in ss if not (s & (P ^ Q))) % pmod
      for Q in B] for P,ss in zip(B,faces)]
assert all(S[i][j] == S[j][i] for i in range(len(B)) for j in range(i))
A = [row[:] for row in S]
pivots, swaps = [], 0
for k in range(len(A)):
    j = next((j for j in range(k,len(A)) if A[j][k]), None)
    if j is None:
        break
    if j != k:
        A[k],A[j] = A[j],A[k]
        swaps += 1
    pivot = A[k][k]
    pivots.append(pivot)
    for j in range(k+1,len(A)):
        c = A[j][k] * pow(pivot,-1,pmod) % pmod
        for h in range(k,len(A)):
            A[j][h] = (A[j][h] - c*A[k][h]) % pmod
lhs = (-1)**swaps * prod(pivots) % pmod if len(pivots) == len(A) else 0
print("mod 11: pivots, row swaps, determinant:", pivots, swaps, lhs)

# Independently evaluate (2) by the subset expansion of the characteristic
# polynomial of each minor. m is the rank table for M_0 = dual / g.
m = [rd[A | bit[g]] - 1 for A in range(I+1)]
def subsets(A):
    B = A
    while True:
        yield B
        if not B:
            return
        B = (B-1) & A

rhs = 1
for K in range(I):
    L = I ^ K
    if any(m[K | bit[i]] == m[K] for i in ids(L)):
        continue
    if any(m[K ^ bit[i]] < m[K] for i in ids(K)):
        continue
    cr = m[I] - m[K]
    beta = (-1)**(cr-1) * sum((-1)**A.bit_count() * (m[I] - m[K | A])
                               for A in subsets(L))
    dr = K.bit_count() - m[K]
    mu = (-1)**dr * sum((-1)**A.bit_count() for A in subsets(K)
                        if A.bit_count() + m[K ^ A] - m[K] == dr)
    n = L.bit_count()
    factor = sum(pow(4,j,pmod) for j in range(n)) % pmod
    print("complement of cyclic flat, beta, mu+, quantum integer mod 11:",
          ids(L), beta, mu, factor)
    rhs = rhs * pow(factor, beta*mu, pmod) % pmod
print("det S_2, published product, [5]_4 (mod 11):",
      lhs, rhs, sum(4**j for j in range(5)) % pmod)
```
