```python
from collections import defaultdict, Counter
from itertools import product
from math import comb

def caps(q, r, d):
    return [d if i % 2 == 0 else q - d for i in range(r)]

def transfer(q, r, d):
    ds = caps(q, r, d)
    target = r * q
    counts = [0] * q
    for beta in range(q):
        for closing in range(ds[-1] + 1):
            # Key: preceding edge count, selected length, complementary residue.
            states = {(closing, 0, 0): 1}
            for i, a in enumerate(ds):
                outgoing = [closing] if i == r - 1 else range(a + 1)
                transitions = {}
                for u in range(ds[i - 1] + 1):
                    transitions[u] = []
                    for v in outgoing:
                        for y in range(q - a + 1):
                            x = (y - beta - u - v) % q
                            w = comb(q - 1, x) * comb(q - a, y) * comb(a, v)
                            transitions[u].append((v, x + y + v, y, w))
                nxt = defaultdict(int)
                lo = target - (r - i - 1) * (2 * q - 1)
                for (u, length, residue), count in states.items():
                    for v, added, y, w in transitions[u]:
                        n = length + added
                        if lo <= n <= target:
                            nxt[v, n, (residue + y) % q] += count * w
                states = nxt
            counts[beta] += states.get((closing, target, beta), 0)
    return counts

# Independent enumeration for the starting case: choose all y_i,v_i first,
# compute beta from the actual y_i, and verify coordinates directly.
q, r, d = 4, 5, 1
ds = caps(q, r, d)
hist = Counter()
best = None
for choices in product(*(list(product(range(q-a+1), range(a+1))) for a in ds)):
    y, v = zip(*choices)
    Y, E = sum(y), sum(v)
    beta = Y % q
    x = tuple((y[i] - Y - v[i-1] - v[i]) % q for i in range(r))
    if sum(x) + Y + E != r*q:
        continue
    coords = tuple(x[i] + Y - y[i] + v[i-1] + v[i] for i in range(r))
    assert all(c % q == 0 for c in coords) and (E - (2-r)*beta) % q == 0
    w = 1
    for i, a in enumerate(ds):
        w *= comb(q-1, x[i]) * comb(q-a, y[i]) * comb(a, v[i])
    hist[beta, E] += w
    witness = (E, x, y, v, coords, w)
    if best is None or witness < best:
        best = witness

base = [sum(w for (b, e), w in hist.items() if b == j) for j in range(q)]
assert base == transfer(q, r, d)
print("start: sequence length, target =", r*(2*q-1), r*q)
print("start: (beta, exact edge count) -> indexed count:", sorted(hist.items()))
print("start: min-edge witness (E,x,y,v,integer coordinate sums,indexed weight):", best)
print("start: edge-deleted N =", sum(w for (b,e), w in hist.items() if e == 0))
for q, ranks in [(4, (5, 7, 9)), (8, (5,))]:
    for r in ranks:
        for d in range(1, q):
            c = base if (q, r, d) == (4, 5, 1) else transfer(q, r, d)
            print("q,r,d =", (q,r,d), "N_by_beta =", c, "N =", sum(c), flush=True)
```
