```python
from collections import Counter, deque

def act(s, p):
    u, v = p
    if s == "a": return (2-u, v)
    if s == "b": return (v, u)
    if s == "c": return (u, -v)
    raise ValueError(s)

P = [(1, 0)]
idx = {P[0]: 0}
word = [""]
parent = [None]
queue = deque([0])
while queue:
    i = queue.popleft()
    if len(word[i]) == 24:
        continue
    for s in "abc":
        v = act(s, P[i])
        if v not in idx:
            j = idx[v] = len(P)
            P.append(v)
            word.append(s + word[i])
            parent.append((s, i))
            queue.append(j)

L = list(map(len, word))
n = len(P)

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def wall(x, y):
    u, v = x
    du, dv = y[0]-u, y[1]-v
    if du == dv == 0: return None
    if dv == 0 and du % 2 == 0: return ("u", u+du//2)
    if du == 0 and dv % 2 == 0: return ("v", v+dv//2)
    if du == dv and (u+v+du) % 2 == 0: return ("u+v", u+v+du)
    if du == -dv and (u-v+du) % 2 == 0: return ("u-v", u-v+du)
    return None

adj = [0]*n
down = [0]*n
diag_down = [0]*n
for j, (u, v) in enumerate(P):
    for i in range(j):
        du, dv = u-P[i][0], v-P[i][1]
        if wall(P[i], P[j]) is not None:
            assert L[i] < L[j]
            adj[i] |= 1 << j
            adj[j] |= 1 << i
            down[j] |= 1 << i
        elif L[i] < L[j] and du != 0 and abs(du) == abs(dv) and du % 2 == 0:
            diag_down[j] |= 1 << i
up = [a ^ d for a, d in zip(adj, down)]

ideal = []
for j in range(n):
    I = 1 << j
    for i in bits(down[j]):
        I |= ideal[i]
    assert down[j].bit_count() == L[j]
    # Independent subword check: omit or use the initial letter of word[j].
    if j:
        s, k = parent[j]
        S = ideal[k]
        for i in bits(ideal[k]):
            S |= 1 << idx[act(s, P[i])]
        assert S == I, (P[j], word[j])
    ideal.append(I)

counts = Counter()
by_step = {}
starts = set()
surviving_starts = set()
first_hit = None
best_miss = None
best_key = None

for p, I in enumerate(ideal):
    q = {i: (adj[i] & I).bit_count() - L[p] for i in bits(I)}
    assert min(q.values()) == 0 and q[p] == 0
    positive = sum(1 << i for i, d in q.items() if d > 0)
    counts["tops_with_positive_defect"] += bool(positive)
    for z in bits(I):
        for x in bits(ideal[z] & diag_down[z]):
            h = abs(P[z][0] - P[x][0]) // 2
            row = by_step.setdefault(h, Counter())
            counts["comparable_triples"] += 1
            row["comparable"] += 1
            if q[z] > q[x]:
                counts["strict_defect_rises"] += 1
                row["rises"] += 1
            if q[x] != 0 or q[z] == 0:
                continue
            counts["zero_to_positive_triples"] += 1
            row["zero_to_positive"] += 1
            starts.add((p, x))
            blockers = up[x] & positive
            if blockers:
                counts["blocked_triples"] += 1
                key = (L[p], blockers.bit_count(), h, p, x, z)
                if best_key is None or key < best_key:
                    best_key, best_miss = key, (p, x, z)
            else:
                counts["surviving_triples"] += 1
                row["surviving"] += 1
                surviving_starts.add((p, x))
                if first_hit is None:
                    first_hit = (p, x, z)

print("tops by minimal length 0..24:", [L.count(k) for k in range(25)])
print("tops:", n, "totals:", {k: counts[k] for k in (
    "tops_with_positive_defect", "comparable_triples", "strict_defect_rises",
    "zero_to_positive_triples", "blocked_triples", "surviving_triples")})
print("distinct (top,start) with diagonal zero-to-positive:", len(starts),
      "surviving:", len(surviving_starts))
print("by |h|: (comparable, strict rises, zero-to-positive, surviving):",
      {h: tuple(r[k] for k in ("comparable","rises","zero_to_positive","surviving"))
       for h, r in sorted(by_step.items())})

def subword_positions(i, j):
    # Shortest subword of word[j] taking the base vertex to P[i].
    best = {P[0]: ()}
    for k in reversed(range(L[j])):
        for v, pos in list(best.items()):
            v1 = act(word[j][k], v)
            cand = (k+1,) + pos
            if v1 not in best or len(cand) < len(best[v1]):
                best[v1] = cand
    assert len(best[P[i]]) == L[i]
    return best[P[i]]

def show(label, triple):
    p, x, z = triple
    I = ideal[p]
    def data(i):
        d = (adj[i] & I).bit_count()
        return (P[i], word[i]+"ac", L[i]+2, d+2, d-L[p])
    print(label, "(point, maximal word, full length, full degree, defect)")
    print("w, x, z:", data(p), data(x), data(z))
    print("subword positions (1-based, minimal words): x in z, z in p:",
          subword_positions(x,z), subword_positions(z,p))
    print("all upward coset neighbors of x: (wall, vertex data)")
    for i in bits(up[x] & I):
        print(wall(P[x], P[i]), data(i))

if first_hit is not None:
    show("COUNTEREXAMPLE", first_hit)
elif best_miss is not None:
    show("REJECTED example (positive first neighbor)", best_miss)
```
