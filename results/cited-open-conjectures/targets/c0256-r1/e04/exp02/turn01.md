```python
from collections import Counter
from itertools import combinations, product

N = 512
FULL = (1 << N) - 1
bit = [1 << x for x in range(N)]

def shift(mask, k):
    # Bit z is set exactly when z+k belongs to mask.
    return (mask >> k) | ((mask << (N-k)) & FULL)

def pack(a, b, c, d):
    P = set()
    for x in range(N):
        t, r = divmod(x, 8)
        i, j, k = r & 1, (r >> 1) & 1, r >> 2
        if (t - a*i - b*j - c*k - d*i*j) % 3:
            P.add(x)
    live = sum(bit[x] for x in P)
    witness = []

    def take(x, y, z):
        nonlocal live
        vertices = {v % N for v in (x, y, z, x+y, x+z, y+z, x+y+z)}
        edge = sum(bit[v] for v in vertices)
        assert live & edge == edge
        live ^= edge
        witness.append((x, y, z))

    for x in range(N):
        if all(live & bit[v % N] for v in (x, 2*x, 3*x)):
            take(x, x, x)
    diagonal = len(witness)

    for x in range(N):
        if live & bit[x] and live & bit[2*x % N]:
            Z = live & shift(live, x) & shift(live, 2*x % N)
            if Z:
                take(x, x, (Z & -Z).bit_length()-1)
    repeated = len(witness)

    for x in range(N):
        if not live & bit[x]:
            continue
        H = live & shift(live, x)
        Y = H
        while Y:
            low = Y & -Y
            y = low.bit_length()-1
            Z = H & shift(H, y)
            if Z:
                take(x, y, (Z & -Z).bit_length()-1)
                break
            Y ^= low

    used = set()
    for triple in witness:
        edge = {sum(I) % N for s in (1, 2, 3) for I in combinations(triple, s)}
        assert edge <= P and used.isdisjoint(edge)
        used.update(edge)
    return len(P)-321, diagonal, repeated, len(witness), witness

rows = {p: pack(*p) for p in product(range(3), repeat=4)}
print("D: palettes, min/max diagonal packing, min/max final packing")
for D in sorted({v[0] for v in rows.values()}):
    group = [v for v in rows.values() if v[0] == D]
    print(D, len(group), (min(v[1] for v in group), max(v[1] for v in group)),
          (min(v[3] for v in group), max(v[3] for v in group)))
for stage in (1, 2, 3):
    margins = [v[stage]-v[0] for v in rows.values()]
    print(("diagonal", "up to two equal", "all cubes")[stage-1],
          "palettes excluded", sum(m > 0 for m in margins),
          "min/max packing minus budget", min(margins), max(margins))
stage = next((s for s in (1, 2, 3) if all(v[s] > v[0] for v in rows.values())), 3)
p = min(rows, key=lambda p: rows[p][stage] - rows[p][0])
D, n1, n2, n3, witness = rows[p]
print("weakest margin at stage", stage, "palette", p, "D", D,
      "stage sizes", (n1, n2, n3), "certificate prefix", witness[:D+1])
print("unresolved palettes", [p for p, v in rows.items() if v[3] <= v[0]])
```
