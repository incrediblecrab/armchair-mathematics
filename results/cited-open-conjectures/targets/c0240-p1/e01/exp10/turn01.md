```python
from collections import defaultdict
from itertools import permutations
from time import monotonic

# In Z/12 the CRT coordinate of x is (x % 3, x % 4).
cases = [
    ("13+1", 13, {0, 1, 3, 9}, {2}),
    ("13+3", 13, {0, 1, 3, 9}, {2, 4, 10}),
    ("12+4", 12, {0, 3, 6, 9}, {1, 2, 4, 8}),
]

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def optimize(closed, weights, initial, seconds):
    # Exact weighted clique search. Each independent color class contributes
    # at most its maximum weight; residual coloring handles unequal weights.
    n = len(weights)
    best = sum(weights[i] for i in initial)
    witness = tuple(initial)
    deadline = monotonic() + seconds
    calls = 0

    def search(P, value, chosen):
        nonlocal best, witness, calls
        calls += 1
        if monotonic() > deadline:
            raise TimeoutError
        if value > best:
            best, witness = value, chosen
        budget = best - value
        vertices = list(bits(P))
        if sum(weights[i] for i in vertices) <= budget:
            return
        residual = {i: weights[i] for i in vertices}
        rem = P
        while rem:
            avail, color = rem, []
            while avail:
                i = (avail & -avail).bit_length() - 1
                color.append(i)
                avail &= ~closed[i]
            w = min(residual[i] for i in color)
            if w > budget:
                break
            budget -= w
            for i in color:
                residual[i] -= w
                if residual[i] == 0:
                    rem ^= 1 << i
        for i in sorted(bits(rem), key=lambda j: -weights[j]):
            P ^= 1 << i
            search(P & closed[i], value + weights[i], chosen + (i,))

    try:
        search((1 << n) - 1, 0, ())
        return best, witness, True, calls
    except TimeoutError:
        return best, witness, False, calls

def row_bound(q, R):
    # Auxiliary bound for one height row, not another candidate B:
    # every pair's XOR must fit inside some R+u. XOR-translate the
    # family to contain 0, so these are ALL its possible vertices.
    r = sum(1 << x for x in R)
    allowed = set()
    for u in range(q):
        t = sum(1 << ((x + u) % q) for x in R)
        s = t
        while True:
            allowed.add(s)
            if not s:
                break
            s = (s - 1) & t
    V = sorted(allowed)
    C = [sum(1 << j for j, y in enumerate(V) if (x ^ y) in allowed)
         for x in V]
    initial = [i for i, x in enumerate(V) if not x & ~r]
    ans, _, exact, calls = optimize(C, [1] * len(V), initial, 20)
    print("row XOR bound", q, "vertices", len(V), "opt/lower", ans,
          "exact", exact, "search nodes", calls, flush=True)
    return ans if exact else None

def profile_graph(q, R, E, m):
    # W(H) is the bitmask of ALL translates containing the hole set H.
    # Bit tq+u means (u,t) passes. W(H union K) = W(H) & W(K).
    # Subset DP gives exact multiplicities, including every multiple-hole
    # fibre, without materializing the individual hole sets.
    full = (1 << (q*m)) - 1
    d = {full: 1}
    repeat = sum(1 << (q*y) for y in range(m))
    for x in range(q):
        r = sum(1 << ((x-a) % q) for a in R)
        e = sum(1 << ((x-a) % q) for a in E)
        for y in range(m):
            cell = r * repeat | (e << (q*y))
            nxt = d.copy()
            for s, w in d.items():
                z = s & cell
                if z:
                    nxt[z] = nxt.get(z, 0) + w
            d = nxt

    # Profiles with the same orbit of W have identical compatibility,
    # including self-compatibility, so their weights can be added.
    mask = (1 << q) - 1
    groups = defaultdict(list)
    for s in d:
        planes = [(s >> (q*y)) & mask for y in range(m)]
        key = (planes[0], *sorted(planes[1:]))
        groups[key].append(s)
    keys = sorted(groups)
    rep = [sum(a << (q*y) for y, a in enumerate(k)) for k in keys]
    inc = [0] * (q*m)
    for j, s in enumerate(rep):
        for i in bits(s):
            inc[i] |= 1 << j
    closed, weights = [], []
    for k in keys:
        orbit = groups[k]
        # Permuting the nonzero heights enumerates every realizable class
        # matching. Intersect the passing-neighbor sets, never union them.
        assert len(orbit) == len(set(permutations(k[1:])))
        good = (1 << len(keys)) - 1
        for s in orbit:
            passing = 0
            for i in bits(s):
                passing |= inc[i]
            good &= passing
        closed.append(good)
        weights.append(sum(d[s] for s in orbit))
    valid = [i for i, c in enumerate(closed) if c & (1 << i)]
    C = [sum(1 << j for j, h in enumerate(valid) if closed[i] & (1 << h))
         for i in valid]
    W = [weights[i] for i in valid]
    labels = [rep[i] for i in valid]
    initial = [i for i, s in enumerate(labels) if s & 1]
    star = sum(1 << i for i in initial)
    assert all((C[i] & star) == star for i in initial)
    assert sum(W[i] for i in initial) == 1 << (m*len(R) + len(E))
    return C, W, labels, initial, (len(d), len(keys), len(valid))

row = {}
base = {}
for name, q, R, E in cases:
    if q not in row:
        row[q] = row_bound(q, R)
    C, W, labels, initial, counts = profile_graph(q, R, E, 1)
    val, wit, exact, nodes = optimize(C, W, initial, 38)
    base[name] = val if exact else None
    target = 1 << (len(R) + len(E))
    print(name, "m=1", "signatures/orbits/self-compatible", counts,
          "opt/lower", val, "target", target, "exact", exact, "nodes", nodes,
          flush=True)
    if val > target:
        print("COUNTEREXAMPLE:", name, 1, "selected W masks",
              [labels[i] for i in wit], flush=True)

for name, q, R, E in cases:
    # If two hole sets have the same fibre parity vector and pass (u,t),
    # their fibres outside R+u are identical: both are subsets of {t}
    # and their parities agree. Thus every one of the first m-1 binary
    # rows has pairwise XOR supported on some translate of R. The parity
    # vector itself has pairwise unions inside translates of R union E.
    # Parity and the first m-1 rows recover the entire hole set.
    proven = base[name] is not None and row[q] is not None
    if proven:
        print(name, "all-m upper bound:", base[name], "*", row[q],
              "^(m-1); canonical lower: 2^(", len(R), "*m+", len(E), ")",
              flush=True)
    for m in ((2, 3) if q == 13 else (5,)):
        C, W, labels, initial, counts = profile_graph(q, R, E, m)
        target = 1 << (m*len(R) + len(E))
        if proven and base[name] * row[q]**(m-1) == target:
            val, wit, exact = target, initial, True
        else:
            val, wit, exact, _ = optimize(C, W, initial, 15)
        print(name, "m", m, "signatures/orbits/self-compatible", counts,
              "opt/lower", val, "target", target, "exact", exact, flush=True)
        if val > target:
            print("COUNTEREXAMPLE:", name, m,
                  "selected canonical W masks", [labels[i] for i in wit],
                  flush=True)
```
