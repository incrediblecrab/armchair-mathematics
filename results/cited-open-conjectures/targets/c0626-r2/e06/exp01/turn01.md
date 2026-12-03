```python
from itertools import product
from functools import cache
from math import comb

q = 9
rows = [r for r in product(range(q), repeat=3) if sum(r) % q == 0]
index = {r: i for i, r in enumerate(rows)}
tables = []
nq_tables = 0

# With all capacities < q, the first two rows uniquely determine the
# third: every column sum must be 0 modulo q.
for i, r in enumerate(rows):
    for j, s in enumerate(rows):
        t = tuple((-x-y) % q for x, y in zip(r, s))
        R = (sum(r), sum(s), sum(t))
        L = sum(R)
        nq_tables += (L == q)
        if L != 4*q:
            continue
        C = tuple(x+y+z for x, y, z in zip(r, s, t))
        heavy = 0
        if sorted(R) == sorted(C) == [q, q, 2*q]:
            heavy = 1 << (3*R.index(2*q) + C.index(2*q))
        tables.append((i, j, index[t], heavy))

def deficits(total, sites):
    if sites == 1:
        yield (total,)
    else:
        for x in range(total+1):
            for d in deficits(total-x, sites-1):
                yield (x,) + d

@cache
def weights(m):
    return [comb(m[0], x)*comb(m[1], y)*comb(m[2], z) for x,y,z in rows]

cuts = []
for I in range(1, 8):
    for J in range(1, 8):
        u, v = I.bit_count(), J.bit_count()
        cells = [3*i+j for i in range(3) for j in range(3)
                 if (I >> i) & 1 and (J >> j) & 1]
        # Largest demand over all nine heavy-row/heavy-column choices.
        cuts.append((u, v, cells, (u+v-2)*q))

slacks = {}
results = []
all_nine = 0
for d in deficits(q-5, 9):
    m = tuple(q-1-x for x in d)
    assert sum(m) == 8*q-4
    A, B, C = weights(m[:3]), weights(m[3:6]), weights(m[6:])
    indexed, mask = 0, 0
    for i, j, k, heavy in tables:
        w = A[i]*B[j]*C[k]
        if w:
            indexed += w
            mask |= heavy
    results.append((indexed, m))
    all_nine += (mask == 511)
    for u, v, cells, demand in cuts:
        slack = sum(m[h] for h in cells) - demand
        key = (u, v)
        slacks[key] = min(slack, slacks.get(key, slack))

print("q, critical length, profiles:", q, 8*q-4, len(results))
print("N_q multiplicity tables under cap q-1:", nq_tables)
print("profiles realizing all nine prescribed margin pairs:", all_nine)
print("minimum nonempty-cut slacks by row/column set sizes:")
for u in (1, 2, 3):
    print([slacks[u, v] for v in (1, 2, 3)])
for name, f in [("minimum", min), ("maximum", max)]:
    value, example = f(results)
    print(name, "indexed N_36:", value, "profiles attaining:", 
          sum(n == value for n, _ in results), "row-major example:", example)
```
