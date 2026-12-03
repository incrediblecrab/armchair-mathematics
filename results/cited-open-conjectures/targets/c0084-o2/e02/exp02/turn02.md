```python
from collections import Counter

A = ((2, -1, 0), (-2, 2, -1), (0, -3, 2))
E = tuple(int(i == j) for i in range(3) for j in range(3))
S = [tuple(int(i == j) - (A[k][j] if i == k else 0)
           for i in range(3) for j in range(3)) for k in range(3)]

def mul(g, h):
    return tuple(sum(g[3*i+k] * h[3*k+j] for k in range(3))
                 for i in range(3) for j in range(3))

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

M, W, ix, R = [E], [()], {E: 0}, []
for v, g in enumerate(M):
    row = []
    if len(W[v]) < 14:
        for s in range(3):
            h = mul(g, S[s])
            if h not in ix:
                ix[h] = len(M)
                M.append(h)
                W.append(W[v] + (s,))
            row.append(ix[h])
    R.append(row)

def prod(word):
    v = 0
    for s in word:
        v = R[v][s]
    return v

def spell(v):
    return ''.join("abc"[s] for s in W[v]) or "e"

L = list(map(len, W))
B = [1 << v for v in range(len(M))]
I, U, C = [], [0]*len(M), [0]*len(M)
for v, word in enumerate(W):
    lo = {prod(word[:j] + word[j+1:]) for j in range(L[v])}
    assert len(lo) == L[v]
    interval = B[v]
    for h in lo:
        U[h] |= B[v]
        if L[h] + 1 == L[v]:
            C[v] |= B[h]
            interval |= I[h]
    I.append(interval)

def partition(k, i, j, m):
    standard = [E]
    for first, second in [(i, j), (j, i)]:
        g = E
        for n in range(1, m+1):
            g = mul(g, S[first if n % 2 else second])
            standard.append(g)
    D = {mul(mul(S[k], h), S[k]) for h in standard}
    assert len(D) == 2*m
    unseen = (1 << len(M)) - 1
    while unseen:
        v = (unseen & -unseen).bit_length() - 1
        halves = [0, 0]
        for h in D:
            u = ix.get(mul(h, M[v]))
            if u is not None:
                halves[L[u] % 2] |= B[u]
        unseen ^= halves[0] | halves[1]
        yield tuple(halves)

groups = {"c<ab>c": list(partition(2, 0, 1, 4)),
          "a<bc>a": list(partition(0, 1, 2, 6))}
stats = {name: Counter() for name in groups}
source_q = {name: Counter() for name in groups}
examples = {}
lookup = Counter()

for w, interval in enumerate(I):
    q = {v: L[v] + (U[v] & interval).bit_count() - L[w] for v in bits(interval)}
    positive = sum(B[v] for v in q if q[v] > 0)
    below = cover_marked = 0
    for z in bits(positive):
        below |= I[z]
        cover_marked |= C[z]
    for x in bits(below & ~positive):
        neighbors = U[x] & positive
        lookup["zero_below_positive"] += 1
        lookup["no_positive_upward_neighbor"] += int(not neighbors)
        lookup["no_positive_upper_cover"] += int(not (B[x] & cover_marked))
        if neighbors and not (B[x] & cover_marked) and "long_edge" not in examples:
            examples["long_edge"] = (spell(w), spell(x),
                                     [(spell(h), q[h]) for h in bits(U[x] & interval)])

    for name, orbits in groups.items():
        c = stats[name]
        for ev, od in orbits:
            ev &= interval
            od &= interval
            a, b = ev.bit_count(), od.bit_count()
            if min(a, b) == 0 or abs(a-b) != 1:
                continue
            c["nontrivial_split_slices"] += 1
            major, minor = (ev, od) if a > b else (od, ev)
            has_rise = False
            for y in bits(major):
                zs = U[y] & minor
                if not zs:
                    continue
                has_rise = True
                source_q[name][q[y]] += zs.bit_count()
                for z in bits(zs):
                    c["upward_slice_rises"] += 1
                    c["also_full_degree_rise"] += int(q[z] > q[y])
                    if q[y] == 0:
                        key = "zero_source_with_zero_lower_cover" if C[y] & ~positive else "zero_source_without_zero_lower_cover"
                        c[key] += 1
                    if name not in examples:
                        examples[name] = dict(w=spell(w), y=spell(y), z=spell(z),
                                              slice_degrees=(min(a,b), max(a,b)),
                                              full_degrees=(L[w]+q[y], L[w]+q[z]))
            c["split_slices_with_upward_rise"] += int(has_rise)

for name in groups:
    print(name, dict(stats[name]), "rise counts by full source defect:", sorted(source_q[name].items()))
print("Full lookup diagnostic:", dict(lookup))
print("Examples:", examples)
```
