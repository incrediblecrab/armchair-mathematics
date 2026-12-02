```python
from itertools import combinations
from collections import Counter

# Paper numbering: 1-2-3-4-5, with 6 attached to 3.
edges = {(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)}
A = tuple(tuple(2 if i == j else -int(tuple(sorted((i, j))) in edges)
                for j in range(6)) for i in range(6))

# h stores the simple-coroot pairings of u^{-1}rho. Its stabilizer is
# trivial, and right multiplication by s_i acts on h by s_i.
def step(h, i):
    return tuple(x - h[i] * k for x, k in zip(h, A[i]))

H = [(1,) * 6]
idx = {H[0]: 0}
word = [()]
for u, h in enumerate(H):
    if len(word[u]) == 10:
        continue
    for i in range(6):
        if h[i] > 0:
            z = step(h, i)
            if z not in idx:
                idx[z] = len(H)
                H.append(z)
                word.append(word[u] + (i,))

n = len(H)
L = list(map(len, word))
poly = [1] + [0] * 10
for exponent in (1, 4, 5, 7, 8, 11):
    poly = [sum(poly[max(0, d-exponent):d+1]) for d in range(11)]
assert poly == [L.count(d) for d in range(11)]
mul = [tuple(idx.get(step(h, i), -1) for i in range(6)) for h in H]
desc = [sum(1 << i for i in range(6) if h[i] < 0) for h in H]

def product(letters):
    u = 0
    for i in letters:
        u = mul[u][i]
        assert u >= 0
    return u

# Re-evaluate each deletion in the group before any order test.
down, ideal = [], []
for u, p in enumerate(word):
    ds = tuple(product(p[:j] + p[j+1:]) for j in range(len(p)))
    assert len(set(ds)) == L[u] and all(L[c] < L[u] for c in ds)
    down.append(ds)
    bits = 1 << u
    for c in ds:
        bits |= ideal[c]
    ideal.append(bits)

tops = [v for v in range(n) if 2 <= L[v] <= 4]
bases = [b for b in range(n) if len(set(word[b])) == 6]
print("E6 length counts 0..10:", poly)
print("Full-support b by length:", sorted(Counter(L[b] for b in bases).items()))

def defects(v):
    bit = 1 << v
    q = [-1] * n
    pos = 0
    for u in range(v, n):
        if ideal[u] & bit:
            q[u] = L[v] - sum((ideal[c] & bit) == 0 for c in down[u])
            assert 0 <= q[u] <= L[v]
            if q[u]:
                pos |= 1 << u
    return q, pos

stats = {k: [0]*6 for k in (2, 3, 4)}
survivors = Counter()
best, best_key = None, None
for v in tops:
    q, pos = defects(v)
    row = stats[L[v]]
    for b in bases:
        if q[b] < 0:
            continue
        row[0] += 1
        if q[b] != 0:
            continue
        row[1] += 1
        inside = ideal[b] & pos
        if not inside:
            continue
        row[2] += 1
        J = 63 & ~(desc[v] | desc[b])
        ordinary = [c for c in down[b] if q[c] > 0]
        eligible = [c for c in ordinary if not (J & desc[c])]
        removed = len(ordinary) - len(eligible)
        row[3] += bool(removed)
        row[4] += (len(eligible) == 1)
        row[5] += (not eligible)
        survivors[len(eligible)] += 1
        key = (len(eligible), -bool(removed), L[b], L[v], -removed, b, v)
        if best_key is None or key < best_key:
            a = (inside & -inside).bit_length() - 1
            best_key, best = key, (v, b, a, J)

print("Columns: comparable pairs | Q(b)=0 | also positive somewhere |",
      "also some positive neighbor removed | exactly one positive survives | no positive survives")
for k, row in stats.items():
    print("length(v) =", k, ":", *row)
print("Eligible-positive-neighbor histogram among zero-base, positive-interval pairs:",
      sorted(survivors.items()))

def show(u):
    return ''.join(str(i+1) for i in word[u]) or 'e'

def nodes(mask):
    return tuple(i+1 for i in range(6) if (mask >> i) & 1)

def embedding(u, z):
    for js in combinations(range(L[z]), L[u]):
        if product(word[z][j] for j in js) == u:
            return tuple(j+1 for j in js)
    raise AssertionError("missing reduced subword")

if best is not None:
    v, b, a, J = best
    q, _ = defects(v)
    def missed(u):
        return tuple(j for j, c in enumerate(down[u], 1) if q[c] < 0)
    print("COUNTEREXAMPLE" if best_key[0] == 0 else "NEAR MISS, NOT A COUNTEREXAMPLE")
    print("v, b, a, J:", show(v), show(b), show(a), nodes(J))
    print("D_R(v), D_R(b):", nodes(desc[v]), nodes(desc[b]))
    print("Positions embedding v in a and a in b:", embedding(v, a), embedding(a, b))
    for label, u in [('b', b), ('a', a)]:
        print(label, "Q =", q[u], "; deletion positions missing v:", missed(u))
    print("All deletions of b: position | reduced c | D_R(c) | Q(c) | status | positions of c missing v")
    for j, c in enumerate(down[b], 1):
        status = "below filter: v not <= c" if q[c] < 0 else (
            "excluded by J" if desc[c] & J else "eligible")
        print(j, show(c), nodes(desc[c]), q[c] if q[c] >= 0 else '-',
              status, missed(c) if q[c] >= 0 else '-')
```
