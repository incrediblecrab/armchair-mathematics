```python
from itertools import product
from functools import lru_cache
from math import factorial
import numpy as np

# Independent exhaustive check: keep the seven information coordinates marked.
# Use only row and column sorting, not code-isomorphism tests or saved levels.
Z = np.array(list(product(range(3), repeat=7)), dtype=np.int16)
one = (Z == 1).sum(axis=1).astype(np.int16)
two = (Z == 2).sum(axis=1).astype(np.int16)
neg = ((-Z % 3) @ (3**np.arange(6, -1, -1))).tolist()
add = np.zeros((1, 1), dtype=np.int16)
small = np.add.outer(np.arange(3, dtype=np.int16), np.arange(3, dtype=np.int16)) % 3
for _ in range(7):
    add = (3*add[:, None, :, None] + small[None, :, None, :]).reshape(3*len(add), -1)

# Each generator is (v | e_i), with sum(v)=-1, and has tag z.
rows = []
for v in range(len(Z)):
    a, b = int(one[v]), int(two[v])
    if (a+2*b) % 3 == 2:
        orbit = factorial(7)//(factorial(a)*factorial(b)*factorial(7-a-b))
        rows.extend((orbit, a, b, z, v) for z in range(3))
rows.sort()
V = np.array([r[-1] for r in rows])
T = np.array([r[-2] for r in rows], dtype=np.int16)
ALL = (1 << len(rows))-1

def bits(x):
    return int.from_bytes(np.packbits(x, bitorder="little").tobytes(), "little")

@lru_cache(maxsize=60000)
def compatible(s, a, b, e):
    h = add[s, V]
    p, m = one[h]+a+1, two[h]+b
    tagzero = (T+e) % 3 == 0
    obstruction = (p+2*m == 15) | (2*p+m == 15)
    return bits(((p != m) | tagzero) & ~(obstruction & tagzero))

# A lexicographically least matrix under the two permutation groups has
# sorted rows (by the key above) and lexicographically sorted columns.
# The first four fields of the row key are column-permutation invariant.
colok, equal = [], []
for E in range(64):
    ok = np.ones(len(rows), dtype=bool)
    for j in range(6):
        if E >> j & 1:
            ok &= Z[V, j] <= Z[V, j+1]
    colok.append(bits(ok))
for v in V:
    equal.append(sum(1 << j for j in range(6) if Z[v,j] == Z[v,j+1]))

nodes = [0]*8
affine = [0]*8
def search(path, words, E, legal):
    d = len(path)
    nodes[d] += 1
    affine[d] += all(rows[i][-2] == 0 for i in path)
    if d == 7:
        P = np.vstack((np.eye(7, dtype=int)[:,:6], -Z[V[path],:6])) % 3
        U = np.column_stack((P, np.r_[np.zeros(7, dtype=int), T[path]]))
        w = (-U.sum(axis=0) - np.eye(7, dtype=int)[6]) % 3
        dp = np.zeros((16,) + (3,)*7, dtype=np.int64)
        dp[(0,)*8] = 1
        for g in np.vstack((U, U, w)):
            dp[1:] += np.roll(dp[:-1], tuple(g), tuple(range(1,8)))
        N = int(dp[(15,)+(0,)*7])
        print("HIT", U.tolist(), w.tolist(), "indexed N15", N, flush=True)
        assert N == 0
        raise SystemExit
    cand = legal & colok[E]
    while cand:
        low = cand & -cand
        i = low.bit_length()-1
        cand ^= low
        v, z = rows[i][-1], rows[i][-2]
        plus = [(int(add[s,v]), a+1, b, (e+z)%3) for s,a,b,e in words]
        minus = [(neg[s], b, a, (-e)%3) for s,a,b,e in plus]
        # Children may break ties between old columns, so do not inherit colok.
        nxt = legal & -(1 << i)
        for word in plus + minus:
            nxt &= compatible(*word)
            if not nxt:
                break
        search(path+[i], words+plus+minus, E & equal[i], nxt)

origin = (0,0,0,0)
search([], [origin], 63, compatible(*origin))
print("depth / surviving sorted tagged matrices / all-zero tags")
for j, (n, a) in enumerate(zip(nodes, affine)):
    print(j, n, a)
```
