```python
from math import comb
from time import monotonic
import numpy as np

# At sizes 7, 8, 9 the capacity bound d <= r-|8-s| is automatic
# whenever d has the required parity. Try to prove these layers suffice.
# For fixed weights, avoiding their parity-only witnesses is an affine
# linear system in b_i = wt(v_i) mod 2. Enumerate sorted weight prefixes;
# an inconsistent prefix eliminates every extension, for every h >= 1.
start = monotonic()
size = np.fromiter((i.bit_count() for i in range(1 << 15)), np.uint8)
weight = np.zeros(1 << 15, dtype=np.uint8)
# Lookup key for an OLD subset before the newest element is added.
rule = np.zeros((16, 8), dtype=np.uint8)
rule[6, [0, 7]] = 1  # size 7: avoiding a witness requires XOR b = 0
rule[7, 0] = 2       # size 8: avoiding a witness requires XOR b = 1
rule[8, [0, 1]] = 1  # size 9: avoiding a witness requires XOR b = 0
visited = [0] * 16
pruned = [0] * 16
survivors = []
total_surviving = total_eliminated = 0
first_prefix = [None] * 16

def search(ws, basis):
    global total_surviving, total_eliminated
    n = len(ws)
    p = 1 << n
    for w in range(ws[-1] if ws else 0, 8):
        visited[n + 1] += 1
        new = weight[p:2*p]
        np.add(weight[:p], w, out=new)
        new &= 7
        B = basis.copy()
        ok = True
        if n >= 6:
            rules = rule[size[:p], new]
            for i in np.flatnonzero(rules):
                # Equation mask shifted left one, RHS in bit zero.
                z = ((p + int(i)) << 1) | int(rules[i] == 2)
                while z > 1:
                    k = z.bit_length() - 1
                    if B[k] == 0:
                        B[k] = z
                        break
                    z ^= B[k]
                if z == 1:
                    ok = False
                    break
        if not ok:
            pruned[n + 1] += 1
            total_eliminated += comb(14 - n + 7 - w, 7 - w)
        elif n + 1 == 15:
            total_surviving += 1
            if len(survivors) < 10:
                # Recover one avoiding parity assignment.
                x = 1
                for k, row in enumerate(B):
                    if row and (row & x).bit_count() & 1:
                        x |= 1 << k
                survivors.append((ws + (w,), x >> 1))
        else:
            search(ws + (w,), B)

search((), [0] * 16)
assert total_eliminated + total_surviving == comb(22, 7)
print("prefix lengths 1..15, visited:", visited[1:])
print("inconsistent at that length:", pruned[1:])
print("full sorted weight tables:", comb(22, 7),
      "eliminated:", total_eliminated, "surviving:", total_surviving)
print("first survivors (weights, parity mask):", survivors)
print("seconds:", round(monotonic() - start, 2))
```
