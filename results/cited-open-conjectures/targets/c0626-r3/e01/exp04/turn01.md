```python
import itertools as it
import numpy as np
from math import comb

# Exhaust all U=V parameters at r=7, including every possible final term W.
r = 7
m = 2*r + 1
q = 3**r
F = range(3)
types = list(it.combinations_with_replacement(F, 2))
idx = np.arange(q)
pows = 3**np.arange(r)
digits = (idx[:, None] // pows) % 3

# Elementwise ternary addition, with coordinate i encoded at place 3**i.
plus = np.zeros((1, 1), dtype=np.uint16)
for i in range(r):
    plus = np.block([[plus + ((u+v) % 3)*int(3**i) for v in F] for u in F])
neg = plus[idx, idx]

# A[h,c] is a bitset of achievable lengths. For an externally prescribed
# correction vector c, coordinate i needs x_i=(y_i+z_i-c_i) mod 3.
def extend(A, a, b):
    p = A.shape[1]
    B = np.zeros((3, 3*p), dtype=np.uint32)
    for y, z in it.product(range(2), repeat=2):
        t = y+z
        T = np.roll(A, (a*y+b*z) % 3, axis=0)
        for c in F:
            B[:, c*p:(c+1)*p] |= T << (t + (t-c) % 3)
    return B

stats = dict(patterns=0, bases=0, bases_missing_m=0, base_W_pairs=0,
             pairs_needing_nonzero_twist_with_W=0, counterexamples=0)
first = None

def examine(A, ab):
    global first
    odd = ((A >> m) & 1).astype(bool)
    even = ((A >> (m-1)) & 1).astype(bool)
    assert not odd[0, 0]  # c=0 forces an even local length in every row.
    U = idx[~(odd[1] | odd[2, neg])]
    W = idx[~even[0]]
    stats['patterns'] += 1
    stats['bases'] += q
    stats['bases_missing_m'] += len(U)
    stats['base_W_pairs'] += q*q
    stats['pairs_needing_nonzero_twist_with_W'] += len(U)*len(W)
    if not len(W):
        return
    for start in range(0, len(U), 96):
        u = U[start:start+96, None]
        bad = ~(even[1, plus[u, W]] | even[2, plus[neg[u], W]])
        n = int(np.count_nonzero(bad))
        stats['counterexamples'] += n
        if n and first is None:
            i, j = np.argwhere(bad)[0]
            first = (ab, int(u[i, 0]), int(W[j]))

def walk(A, ab, lo):
    if len(ab) == r:
        examine(A, ab)
        return
    for j in range(lo, len(types)):
        walk(extend(A, *types[j]), ab+(types[j],), j)

A = np.zeros((3, 1), dtype=np.uint32)
A[0, 0] = 1
walk(A, (), 0)
assert stats['patterns'] == comb(r+5, 5)
print("r, m, sequence length:", r, m, 2*m-1)
print("Counts use sorted coefficient-pair lists, with U,W still labelled:", stats)

def indexed_check(ab, u, w):
    S = []
    for i, (a,b) in enumerate(ab):
        e = int(pows[i])
        S.extend((e, e, int(plus[neg[e], (0,u,neg[u])[a]]),
                         int(plus[neg[e], (0,u,neg[u])[b]])))
    S.append(w)
    T = np.zeros((m+1, q), dtype=np.uint64)
    T[0,0] = 1
    for g in S:
        T[1:] += T[:-1, plus[neg[g]]]
    assert int(T[m].sum()) == comb(len(S), m)
    return int(T[m,0])

if first is not None:
    ab,u,w = first
    print("CANDIDATE (a,b), U=V, W:", ab, digits[u].tolist(), digits[w].tolist())
    print("Independent indexed N_m:", indexed_check(ab,u,w))
else:
    ab = ((0,1),(0,1),(0,2),(1,1),(1,2),(2,2),(2,2))
    print("No candidate. Independent indexed sanity example:",
          "ab=",ab,"U=",digits[457].tolist(),"W=",digits[1035].tolist(),
          "N_m=",indexed_check(ab,457,1035))
```
