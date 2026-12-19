```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import accumulate, product
from math import comb, prod

# Orbit keys count omissions in {1,2,3}, {4}, {5,6,7}, respectively.
orbits = defaultdict(list)
for u in range(128):
    if u.bit_count() <= 2 or (
        u.bit_count() == 3 and (u == 7 or (u & 8 and u & 7))
    ):
        key = ((u & 7).bit_count(), (u >> 3) & 1, (u >> 4).bit_count())
        orbits[key].append(127 ^ u)

keys = sorted(orbits)
O = [orbits[key] for key in keys]
I = range(len(O))
traces = [(t, i) for i in I for t in O[i]]
k = [orbit[0].bit_count() for orbit in O]
assert len(O) == 12 and len(traces) == 42
assert min((t & u).bit_count() for t, _ in traces for u, _ in traces) == 2

D = [[max((t ^ u).bit_count() for t in O[i] for u in O[j])
      for j in I] for i in I]
assert all(D[i][j] == sum(min(a+b, 2*d-a-b)
                            for a, b, d in zip(keys[i], keys[j], (3, 1, 3)))
           for i in I for j in I)
print("orbit order:", keys)
print("multiplicities:", list(map(len, O)))
print("distance matrix, including diagonals:")
for row in D:
    print(*row)

def round_up(i, x):
    return x + (k[i] - x) % 2

lo = [round_up(i, (D[i][i] + 1)//2) for i in I]
# At hi[i] every off-diagonal constraint incident to i holds even
# with all other coordinates at lo. Nothing larger can be minimal.
hi = [min(6 + k[i] % 2,
          round_up(i, max([lo[i]] + [D[i][j]-lo[j] for j in I if j != i])))
      for i in I]
domains = [range(lo[i], hi[i]+1, 2) for i in I]
pairs = [(i, j) for i in I for j in range(i)]
frontier = []
feasible = 0
for h in product(*domains):
    if any(h[i]+h[j] < D[i][j] for i, j in pairs):
        continue
    feasible += 1
    # In this upward-closed feasible region, minimality is equivalent
    # to having no feasible single-coordinate decrement by two.
    if all(h[i] == lo[i] or any(h[i]-2+h[j] < D[i][j] for j in I if j != i)
           for i in I):
        frontier.append(h)
assert frontier
print("lo:", lo, "hi:", hi)
print("bounded vectors:", prod(map(len, domains)),
      "feasible therein:", feasible, "componentwise minimal:", len(frontier))

def K(m, t):
    r = m - (m-t) % 2
    return (1 << (m-r)) * sum(comb(r, j) for j in range((r-t)//2+1))

rows = []
all_winners = set()
print("q s n | class maximum | product maximum | deficit | best split m | optimal h IDs")
for q, s in product((10, 12, 14), range(32, 49, 2)):
    n = 2 + q + s
    L = n - 7
    tail = list(accumulate(comb(L, j) for j in range(L+1)))
    def radii(h):
        return tuple((n-q-k[i]-h[i])//2 for i in I)
    weights = [{x: len(O[i])*tail[(n-q-k[i]-x)//2] for x in domains[i]} for i in I]
    sizes = [sum(weights[i][h[i]] for i in I) for h in frontier]
    A = max(sizes)
    ids = tuple(j for j, a in enumerate(sizes) if a == A)
    all_winners.update(ids)
    splits = {m: K(m, 2)*K(n-m, q) for m in range(2, n-q+1)}
    P = max(splits.values())
    ms = tuple(m for m in splits if splits[m] == P)
    for idx in ids:
        b = radii(frontier[idx])
        assert all(0 <= x <= L for x in b)
        assert A == sum(tail[b[i]] for _, i in traces)
        assert max((t | u).bit_count() + min(L, b[i]+b[j])
                   for t, i in traces for u, j in traces) <= n-q
    b = radii(frontier[ids[0]])
    rows.append((P-A, P, A, n, q, s, ms, ids, b))
    print(q, s, n, "|", A, "|", P, "|", P-A, "|", ms, "|", ids)

print("winning h vectors:", {i: frontier[i] for i in sorted(all_winners)})
print("wins / ties / losses:", tuple(sum(test(r[0]) for r in rows) for test in
                                       (lambda d: d < 0, lambda d: d == 0, lambda d: d > 0)))
for label, criterion in (
    ("smallest cardinality deficit", lambda r: r[0]),
    ("smallest deficit relative to product", lambda r: Fraction(r[0], r[1])),
    ("smallest uniform-measure deficit", lambda r: Fraction(r[0], 1 << r[3])),
):
    v = min(map(criterion, rows))
    for row in rows:
        if criterion(row) != v:
            continue
        gap, P, A, n, q, s, ms, ids, b = row
        print(label, v, "| (n,p,q,s)", (n,2,q,s), "| A,P", A,P,
              "| product factors", [(m,K(m,2),K(n-m,q)) for m in ms],
              "| radii", b, "| trace counts by radius",
              dict(sorted(Counter(b[i] for _, i in traces).items())))
```
