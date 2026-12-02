```python
from collections import defaultdict
from functools import lru_cache
from itertools import permutations, product
from time import monotonic
import hashlib
import numpy as np

start = monotonic()
C = range(4)
bits = (1, 2, 4, 8)
perms = [(p, [sum(bits[p[i]] for i in C if m & bits[i]) for m in range(16)])
         for p in permutations(C)]
orbit, reps, by = {}, [], defaultdict(list)
for a, b in product(C, repeat=2):
    for A, B in product(range(16), repeat=2):
        if not (A & bits[b] and B & bits[a]):
            continue
        row = (a, b, A, B)
        if row not in orbit:
            i = len(reps)
            reps.append(row)
            for p, pm in perms:
                orbit[p[a], p[b], pm[A], pm[B]] = i
        by[a, b].append((A, B, orbit[row]))
assert len(reps) == 60 and len(orbit) == 1024

# Compile the three distinct orbit-level join operations.
rel = [[[0] * 64 for _ in range(64)] for _ in range(3)]
for b in (0, 1):
    for w in C:
        for A, X, i in by[0, w]:
            for Y, B, j in by[w, b]:
                U, W, V = A | bits[b], X | Y, B | 1
                out = 1 << orbit[0, b, U, V]
                for k, need in enumerate((2, 3)):
                    if W.bit_count() >= need:
                        rel[k][i][j] |= out
                if b and w > 1:
                    for z in bits:
                        if (W | z).bit_count() >= 3:
                            rel[2][i][j] |= 1 << orbit[0, b, U | z, V | z]

H = np.arange(8)
def lut(a):
    t = a.shape[1:]
    a = a.reshape((8, 8) + t)
    r = np.zeros((8, 256) + t, dtype=np.uint64)
    for h in range(8):
        s = 1 << h
        r[:, s:2*s] = r[:, :s] | a[:, h:h+1]
    return r

first = {}
for k, a in enumerate(np.array(rel, dtype=np.uint64)):
    first[k, False], first[k, True] = lut(a), lut(a.T)

@lru_cache(maxsize=768)
def lift(k, rev, mask):
    ix = np.frombuffer(mask.to_bytes(8, "little"), dtype=np.uint8)
    return lut(np.bitwise_or.reduce(first[k, rev][H, ix], axis=0))

states, sizes, trees, ids = [], [], [], {}
layers = defaultdict(lambda: defaultdict(list))
def add(d, e, m, n, tree):
    key = d, e, m
    if key not in ids:
        i = ids[key] = len(states)
        states.append(key)
        sizes.append(n)
        trees.append(tree)
        layers[n][d, e].append(i)

edge = {(a, b, bits[b], bits[a]) for a, b in product(C, repeat=2)}
add(1, 1, sum(1 << i for i in {orbit[x] for x in edge}), 2, None)
accept = {(d, e): sum(1 << i for i, (_, _, A, B) in enumerate(reps)
                      if A.bit_count() >= d and B.bit_count() >= e)
          for d, e in product(range(1, 4), repeat=2)}

@lru_cache(maxsize=None)
def expr(i):
    if trees[i] is None:
        return "E"
    c, l, r = trees[i]
    return ("S" if c else "J") + f"({expr(l)},{expr(r)})"

# Exhaust sizes until every ordered pair of discovered tables has been joined
# both ways. A centered join of children of size at most M has size at most 2M.
n, largest, checks = 3, 2, 0
try:
    while n <= 2*largest:
        before = len(states)
        for c in (0, 1):
            for nl in range(2, n):
                nr = n + 1 - c - nl
                if not 2 <= nr < n:
                    continue
                for (d, x), left in layers[nl].items():
                    for (y, e), right in layers[nr].items():
                        k = 2 if c else int(x + y >= 3)
                        od, oe = min(3, d+1+c), min(3, e+1+c)
                        rev = len(right) < len(left)
                        small, large = (right, left) if rev else (left, right)
                        bs = np.array([states[i][2] for i in large], dtype="<u8")
                        bs = bs.view(np.uint8).reshape(-1, 8).T
                        checks += len(small) * len(large)
                        for i in small:
                            if monotonic() - start > 210:
                                raise TimeoutError
                            f = lift(k, rev, states[i][2])
                            out = np.bitwise_or.reduce(f[H[:, None], bs], axis=0)
                            vals, indices = np.unique(out, return_index=True)
                            for m, j in zip(vals.tolist(), indices.tolist()):
                                l, r = (large[j], i) if rev else (i, large[j])
                                add(od, oe, int(m), n, (c, l, r))
        if len(states) > before:
            largest = n
            print("minimum size", n, "new", len(states)-before, "total", len(states), flush=True)
        n += 1
    assert checks == 2*len(states)**2
    print("LITERAL FIXED POINT", len(states), "ordered join checks", checks,
          "largest minimum size", largest, "last size examined", n-1, flush=True)
except TimeoutError:
    print("closure search timed out at size", n, flush=True)

def digest(indices):
    s = "".join(f"{d},{e},{m:015x}\n" for d, e, m in sorted(states[i] for i in indices))
    return hashlib.sha256(s.encode("ascii")).hexdigest()

upto16 = [i for i, s in enumerate(sizes) if s <= 16]
print("through 16", len(upto16), digest(upto16))
bad = [i for i, (d, e, m) in enumerate(states) if not m & accept[d, e]]
print("all tables digest", digest(range(len(states))), "rejecting", len(bad))
if bad:
    i = bad[0]
    print("REJECT", sizes[i], expr(i), states[i], flush=True)

basis = defaultdict(list)
for i in sorted(range(len(states)), key=lambda j: states[j][2].bit_count()):
    d, e, m = states[i]
    if not any((states[j][2] & m) == states[j][2] for j in basis[d, e]):
        basis[d, e].append(i)
bi = sorted((i for group in basis.values() for i in group), key=states.__getitem__)

# Independent verifier: actual palette labels, no orbit normalization, bitset
# products, dominance pruning, or precomputed transition relation.
def raw_join(L, R, centered):
    du, dx, left = L
    dy, dv, right = R
    need = min(3, dx + dy + centered)
    out = set()
    partner = defaultdict(list)
    for w, v, Y, B in right:
        partner[w].append((v, Y, B))
    for u, w, A, X in left:
        for v, Y, B in partner[w]:
            if centered and len({u, w, v}) != 3:
                continue
            for z in (bits if centered else (0,)):
                if (X | Y | z).bit_count() >= need:
                    out.add((u, v, A | bits[v] | z, B | bits[u] | z))
    return min(3, du+1+centered), min(3, dv+1+centered), out

@lru_cache(maxsize=None)
def rebuild(i):
    if trees[i] is None:
        return 1, 1, edge
    c, l, r = trees[i]
    return raw_join(rebuild(l), rebuild(r), c)

for i in bi:
    d, e, rows = rebuild(i)
    mask = states[i][2]
    assert (d, e) == states[i][:2]
    assert rows == {row for row, j in orbit.items() if mask & (1 << j)}
    acc = sum(A.bit_count() >= d and B.bit_count() >= e for _, _, A, B in rows)
    assert acc
    print("B", d, e, f"{mask:015x}", expr(i), "labeled rows", len(rows), "accepting", acc)

assert 0 in bi
verified = 0
for i, j, c in product(bi, bi, (0, 1)):
    d, e, rows = raw_join(rebuild(i), rebuild(j), c)
    assert any(rebuild(h)[2] <= rows for h in basis[d, e]), (expr(i), expr(j), c)
    verified += 1
print("independently verified labeled-row containment checks", verified,
      "basis digest", digest(bi), flush=True)
```
