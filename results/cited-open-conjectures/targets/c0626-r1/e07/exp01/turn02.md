```python
from collections import Counter
from functools import lru_cache
from itertools import islice
import numpy as np

# Independent exhaustiveness check for Property B at 11, without assuming
# that all length-21 atoms have the normal form used in the deletion census.
p = 11
V = [(0, 1)] + [(1, d) for d in range(p)]
D = len(V)
E = np.array([[(a*y-b*x) % p for x, y in V] for a, b in V], dtype=np.int32)
inv = np.array([[pow(int(v), p-2, p) for v in r] for r in E], dtype=np.int32)
pw = np.array([[pow(v, k, p) for k in range(11)] for v in range(p)], dtype=np.int32)
Enz = E.copy()
np.fill_diagonal(Enz, 1)

@lru_cache(None)
def tails(n, total, cap):
    if n == 0:
        return ((),) if total == 0 else ()
    return tuple((v,) + t for v in range(max(0, total-(n-1)*cap), min(total, cap)+1)
                 for t in tails(n-1, total-v, cap))

def profiles():
    # A length-21 atom cannot have 11 terms in the same projective
    # direction: D(C11)=11. PGL(2,11) sends its ordered three most
    # populated directions to the first three directions in V.
    for a in range(1, 11):
        for b in range(1, a+1):
            for c in range(1, b+1):
                left = 21-a-b-c
                if 0 <= left <= 9*c:
                    for tail in tails(9, left, c):
                        yield (a,b,c) + tail

full = (1 << 121)-1
low = [sum(((1 << (p-x))-1) << (p*y) for y in range(p)) for x in range(p)]
def is_atom(A):
    if sum(x for x,y in A) % p or sum(y for x,y in A) % p:
        return False
    # With total zero it suffices to check a single deletion for zero-sum-freeness.
    S = 1
    for x,y in A[:-1]:
        T = ((S & low[x]) << x) | ((S & (full ^ low[x])) >> (p-x))
        shift = p*y
        T = ((T << shift) & full) | (T >> (121-shift))
        if T & 1:
            return False
        S |= T
    return True

def direct_coefficient(m, i):
    # Coefficient of X^10 Y^10 in the homogeneous product after deletion i.
    P = [1] + [0]*10
    for j,(a,b) in enumerate(V):
        for _ in range(m[j] - int(i == j)):
            P = [(a*v + (b*P[k-1] if k else 0)) % p for k,v in enumerate(P)]
    return P[10]

# For each deletion i of an atom, prod_{j!=i}(1-[g_j]) has identity
# coefficient 1. In F11[X,Y]/(X^11,Y^11), X=1-[e1], Y=1-[e2], it
# equals its top-degree term, and X^10 Y^10 has identity coefficient 1.
# Writing g_j=lambda_j v_j, this gives lambda_i=K*C_i, with
# K=prod lambda_j and C_i=[X^10 Y^10] prod_{j!=i}(v_j dot (X,Y)).
# Thus an occupied direction has only one scalar; a global dilation
# normalizes that scalar to C_i. Also prod_i C_i^(m_i)=1 since K^20=1.
stats = [Counter() for _ in range(4)]
examples = {}
it = profiles()
while batch := list(islice(it, 4096)):
    M = np.array(batch, dtype=np.int32)
    T = np.ones_like(M)
    for j in range(D):
        T = (T * pw[Enz[:, j][None, :], M[:, j, None]]) % p

    # For any degree-20 homogeneous F, [X^10Y^10]F is minus the
    # sum of its evaluations on P^1(F11). At direction q use the
    # perpendicular of V[q] as representative. For deletion i only
    # unoccupied q, or q=i of multiplicity one, can contribute.
    C = (-((T*(M == 0)) @ inv + T*(M == 1))) % p
    for i in range(D):
        if batch[0][i]:
            assert C[0,i] == direct_coefficient(batch[0], i)

    good = np.all((C != 0) | (M == 0), axis=1)
    prod = np.ones(len(M), dtype=np.int32)
    for j in range(D):
        prod = (prod * pw[C[:,j], M[:,j]]) % p
    keep = good & (prod == 1)
    for s,sel in zip(stats, (np.ones(len(M), dtype=bool), good, keep)):
        s.update(map(int, M[sel, 0]))
    for k in np.flatnonzero(keep):
        m = batch[k]
        A = [((a*int(lam)) % p, (b*int(lam)) % p)
             for (a,b),lam,count in zip(V, C[k], m) for _ in range(count)]
        if is_atom(A):
            stats[3][m[0]] += 1
            examples.setdefault(m[0], (m, sorted(Counter(A).items())))

print("max direction occupancy : profiles, nonvanishing, scalar-product consistent, actual atoms")
for a in sorted(stats[0]):
    print(a, *(s[a] for s in stats))
print("atom examples by maximum:", examples)
print("Property B exceptions:", sum(n for a,n in stats[3].items() if a < 10))
assert stats[3][10] > 0
```
