```python
from math import comb

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def has_clique(adj, p, k):
    while p.bit_count() >= k:
        if k == 1:
            return True
        b = p & -p
        p ^= b
        if has_clique(adj, p & adj[b.bit_length() - 1], k - 1):
            return True
    return False

def find_join(adj, s):
    full = (1 << len(adj)) - 1
    eligible = sum(1 << v for v, nb in enumerate(adj) if nb.bit_count() >= s + 4)

    def path(rest, choices, prefix):
        for v in bits(choices):
            seq = prefix + (v,)
            if len(seq) == 5:
                return seq
            rem = rest ^ (1 << v)
            ans = path(rem, rem & adj[v], seq)
            if ans is not None:
                return ans
        return None

    def centers(p, common, left, center):
        if common.bit_count() < left + 5:
            return None
        if left == 0:
            seq = path(common, common, ())
            return None if seq is None else (center, seq)
        while p.bit_count() >= left:
            b = p & -p
            p ^= b
            v = b.bit_length() - 1
            ans = centers(p & adj[v], common & adj[v], left - 1, center + (v,))
            if ans is not None:
                return ans
        return None

    return centers(eligible, full, s, ())

def add_edge(adj, x, y):
    out = adj.copy()
    assert not (out[x] >> y & 1)
    out[x] |= 1 << y
    out[y] |= 1 << x
    return out

# Positive saturation control: K8 joined to two disjoint copies of K4.
control = [sum(1 << j for j in range(16) if i != j and
               (min(i, j) < 8 or i // 4 == j // 4)) for i in range(16)]
assert find_join(control, 8) is None
assert all(find_join(add_edge(control, x, y), 8) is not None
           for x in range(8, 12) for y in range(12, 16))

print("Counts are (rotation representatives, raw mask triples).", flush=True)
print("t s m satP5 RHS | total below common-clique-pass original-free-after-pass saturated", flush=True)
for t in (8, 9, 10):
    full = (1 << t) - 1
    ds = range(1, t // 2 + 1)
    def rot(x, i):
        return ((x << i) | (x >> (t - i))) & full

    layers = []
    for mask in range(1 << len(ds)):
        D = 0
        for d in ds:
            if mask >> (d - 1) & 1:
                D |= (1 << d) | (1 << (t - d))
        layers.append((D, [rot(D, i) for i in range(t)],
                       [d for d in ds if not (D >> d & 1)]))

    cross = []
    for C in range(1 << t):
        orbit = {rot(C, i) for i in range(t)}
        if C != min(orbit):
            continue
        neg = sum(1 << ((-c) % t) for c in bits(C))
        cross.append((C, len(orbit), [rot(C, i) << t for i in range(t)],
                      [rot(neg, i) for i in range(t)],
                      [(0, t + c) for c in bits(full ^ C)]))
    assert sum(row[1] for row in cross) == 1 << t

    ss = range(t - 2, t + 1)
    satp = {s: (5 * (2*t - s) + 1) // 6 for s in ss}
    rhs = {s: comb(s, 2) + s * (2*t - s) + satp[s] for s in ss}
    counts = {s: [[0, 0] for _ in range(5)] for s in ss}
    def count(s, stage, weight):
        counts[s][stage][0] += 1
        counts[s][stage][1] += weight

    for A, rowsA, missA in layers:
        for B, rowsB, missB in layers:
            missing_layers = [(0, d) for d in missA] + [(t, t+d) for d in missB]
            internal = t * (A.bit_count() + B.bit_count()) // 2
            for C, weight, toB, toA, missing_cross in cross:
                edges = internal + t * C.bit_count()
                active = []
                for s in ss:
                    count(s, 0, weight)
                    if edges < rhs[s]:
                        count(s, 1, weight)
                        active.append(s)
                if not active:
                    continue
                adj = [a | c for a, c in zip(rowsA, toB)] + [
                    (b << t) | c for b, c in zip(rowsB, toA)]
                reps = missing_layers + missing_cross
                common = sorted({adj[x] & adj[y] for x, y in reps}, key=int.bit_count)
                for s in active:
                    if common[0].bit_count() < s or not all(has_clique(adj, p, s) for p in common):
                        continue
                    count(s, 2, weight)
                    if find_join(adj, s) is not None:
                        continue
                    count(s, 3, weight)
                    witnesses = []
                    for x, y in reps:
                        hit = find_join(add_edge(adj, x, y), s)
                        if hit is None:
                            break
                        witnesses.append(((x, y), *hit))
                    else:
                        count(s, 4, weight)
                        print("HIT t,s,A,B,C,edges,RHS,original_hits,witnesses:",
                              t, s, list(bits(A)), list(bits(B)), list(bits(C)),
                              edges, rhs[s], 0, witnesses, flush=True)
    for s in ss:
        assert counts[s][0][1] == 1 << (2 * len(ds) + t)
        print(t, s, 2*t-s, satp[s], rhs[s], "|",
              *(tuple(pair) for pair in counts[s]), flush=True)
```
