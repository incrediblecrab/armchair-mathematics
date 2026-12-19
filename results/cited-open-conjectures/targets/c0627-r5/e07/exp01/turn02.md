```python
from collections import Counter
from itertools import combinations, product
from math import comb, prod

# One packet configuration admits both quotient types, so the two lifts can
# be checked against exactly the same threshold sequences, extras included.
r, k, B = 4, 5, 12
zero = (0, 0, 0, 0)

def add(a, b):
    return tuple((x + y) % 4 for x, y in zip(a, b))

def mul(j, a):
    return tuple(j * x % 4 for x in a)

def sub(a, b):
    return add(a, mul(-1, b))

def total(seq):
    s = zero
    for a in seq:
        s = add(s, a)
    return s

def coset(a):
    return (a[2] % 2, a[3] % 2)

H = set(product(range(4), range(4), (0, 2), (0, 2)))
diff = [(1, 0, 0, 0), (0, 1, 0, 0), (1, 0, 2, 0)]
diff.append(sub((2, 0, 0, 0), total(diff)))
w = (0, 0, 0, 2)
points = (zero, diff[0], zero, diff[1], zero, diff[2], w, add(w, diff[3]))
pack = tuple(v for v in points for _ in range(3))
packet_sum = total(pack)
alphabet = ((0, 0, 1, 0), (1, 0, 1, 0), (0, 1, 1, 0),
            (0, 0, 0, 1), (1, 0, 0, 1), (0, 1, 0, 1),
            (0, 0, 1, 1), (1, 1, 1, 1))
assert all(a not in H for a in alphabet)

def lift(drop):
    K, orders, slots = {zero}, [], []
    for i in range(3):
        if i == drop:
            continue
        o = next(j for j in range(1, 5) if mul(j, diff[i]) in K)
        orders.append(o)
        slots.extend([(2*i, 2*i+1)] * (o-1))
        K = {add(v, mul(j, diff[i])) for v in K for j in range(o)}
    x = diff[drop]
    n = next(j for j in range(1, 5) if mul(j, x) in K)
    assert len(H) == 2*n*len(K)
    a, b, c, d = 2*drop, 2*drop+1, 6, 7
    if sub(sub(points[d], points[c]), x) not in K:
        c, d = d, c
    assert sub(sub(points[d], points[c]), x) in K
    left = (n-1)//2
    slots += [(a, b)]*left + [(c, d)]*(n-1-left) + [(a, c)]

    used = Counter()
    def allocate(endpoint):
        assert used[endpoint] < 3
        idx = 3*endpoint + used[endpoint]
        used[endpoint] += 1
        return idx
    switches = [(allocate(u), allocate(v)) for u, v in slots]
    free = sorted(set(range(len(pack))) - {i for slot in switches for i in slot})
    lifted = {}
    for ids in product(*switches):
        lifted.setdefault(total(pack[i] for i in ids), ids)
    assert set(lifted) == H
    witnesses = []
    for retained_extras in range(3):
        f = B - retained_extras - len(switches)
        assert 0 <= f <= len(free)
        filler = tuple(free[:f])
        shift = total(pack[i] for i in filler)
        layer = {add(s, shift): ids + filler for s, ids in lifted.items()}
        assert set(layer) == H
        witnesses.append(layer)
    print("drop, |K|, relative orders, quotient, switches, unused packet copies:",
          drop, len(K), orders, (n, 2), len(switches), len(free))
    return witnesses

lifts = [lift(2), lift(1)]

# Independent indexed DP on packets; convolve with every bounded extra profile.
dp = [Counter() for _ in range(B+1)]
dp[0][zero] = 1
for i, v in enumerate(pack):
    for j in range(min(B, i+1), 0, -1):
        for s, ways in dp[j-1].items():
            dp[j][add(s, v)] += ways
assert all(sum(layer.values()) == comb(len(pack), j) for j, layer in enumerate(dp))

profiles = {}
for p in product(range(3), repeat=len(alphabet)):
    if sum(p) <= 8:
        profiles[p] = (sum(p), total(mul(j, v) for j, v in zip(p, alphabet)))

retained_hist = Counter()
best, largest = None, 0
for cap, (size, extra_sum) in profiles.items():
    if size != 8:
        continue
    extras = tuple(v for v, j in zip(alphabet, cap) for _ in range(j))
    S = pack + extras
    target = add(packet_sum, extra_sum)
    assert len(S) == 4*k+B and sum(j//3 for j in Counter(S).values()) == 2*r

    # Shortest representation of the total extra coset, using actual extra indices.
    keep = next(ids for c in range(3) for ids in combinations(range(8), c)
                if coset(total(extras[i] for i in ids)) == coset(extra_sum))
    retained_hist[len(keep)] += 1
    packet_target = sub(target, total(extras[i] for i in keep))
    for lift_layers in lifts:
        ids = lift_layers[len(keep)][packet_target] + tuple(len(pack)+i for i in keep)
        I = set(ids)
        assert len(ids) == len(I) == B and total(S[i] for i in I) == target
        assert total(v for i, v in enumerate(S) if i not in I) == zero

    count = 0
    for p in product(*(range(j+1) for j in cap)):
        j, s = profiles[p]
        count += prod(comb(a, b) for a, b in zip(cap, p)) * dp[B-j][sub(target, s)]
    assert count > 0
    largest = max(largest, count)
    if best is None or count < best[0]:
        best = (count, cap, target, tuple(sorted(I)))

print("packet endpoints:", points, "packet sum:", packet_sum)
print("extra profiles:", sum(retained_hist.values()), "retained histogram:", sorted(retained_hist.items()))
print("unrestricted indexed N20 range:", best[0], largest)
print("minimum: N20, extra capacities, full sum, zero-based complement indices:", best)
```
