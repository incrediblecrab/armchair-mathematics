```python
import itertools as it
import math
from functools import cache
import numpy as np

D, S, F = 1 << 13, 1 << 24, 1 << 48

def parts(n, least=1):
    if n == 0:
        yield ()
    for s in range(least, min(n, 11) + 1):
        for tail in parts(n - s, s):
            yield (s,) + tail

def runs(p):
    return [(s, len(tuple(g))) for s, g in it.groupby(p)]

children, by_size, lookup = [], [[] for _ in range(12)], {}
for n in range(1, 12):
    for p in parts(n - 1):
        pools = [it.combinations_with_replacement(by_size[s], m) for s, m in runs(p)]
        for groups in it.product(*pools):
            T = tuple(it.chain.from_iterable(groups))
            j = len(children)
            assert T not in lookup
            children.append(T)
            by_size[n].append(j)
            lookup[T] = j
assert list(map(len, by_size[1:])) == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842]

# At x=a/d, p=det(aI-dA), b=det((aI-dA) with root deleted).
# The root pivot is p/b; h(x)=d*b/p. All determinants are odd.
def eliminate(a, d2, sub):
    p, b, neg = a, 1, 0
    for u, v, c in sub:
        p, b = p*u - d2*b*v, b*u
        neg += c
    return p, b, neg + ((p < 0) != (b < 0))

def above(T, a, d):
    d2 = d*d
    def visit(kids):
        return eliminate(a, d2, (visit(children[j]) for j in kids))
    return visit(T)[2]

def odd_below(T, rank, d):
    # Return the greatest odd a with a/d below eigenvalue 'rank'.
    lo, hi = -1, 3*d
    while hi - lo > 1:
        m = (lo + hi) // 2
        if above(T, 2*m + 1, d) >= rank:
            lo = m
        else:
            hi = m
    return 2*lo + 1

branch_level = [odd_below(T, 1, D) for T in children]
levels, level_id = np.unique(np.array(branch_level, dtype=np.int64), return_inverse=True)
B = len(children)
low_h = np.empty((len(levels), B), dtype=np.int64)
high_h = np.empty_like(low_h)
low_neg = np.empty(low_h.shape, dtype=np.int8)

def branch_table(a):
    states = []
    for kids in children:
        states.append(eliminate(a, D*D, (states[j] for j in kids)))
    h = [(S*D*b)//p for p, b, c in states]
    assert max(map(abs, h)) < 1 << 55  # even a sum of 22 fits int64
    return h, [c for p, b, c in states]

for i, level in enumerate(levels.tolist()):
    low_h[i], low_neg[i] = branch_table(level - 4)
    high_h[i], _ = branch_table(level + 6)

@cache
def options(s, m):
    ids = by_size[s]
    count = math.comb(len(ids) + m - 1, m)
    seq = it.chain.from_iterable(it.combinations_with_replacement(ids, m))
    return np.fromiter(seq, dtype=np.int16, count=count*m).reshape(count, m)

near = []
total = passed_low = passed_high_only = 0
by_largest = [0]*12
for p in parts(22):
    pools = [options(s, m) for s, m in runs(p)]
    number = math.prod(len(pool) for pool in pools)
    total += number
    by_largest[p[-1]] += number
    for start in range(0, number, 32768):
        ix = np.arange(start, min(start + 32768, number), dtype=np.int64)
        rows = np.empty((len(ix), len(p)), dtype=np.int16)
        col = 0
        for pool in pools:
            w = pool.shape[1]
            rows[:, col:col+w] = pool[ix % len(pool)]
            ix //= len(pool)
            col += w

        # If r is the largest branch radius, beta <= r < R by interlacing
        # and strict Perron monotonicity. L/D < r < (L+2)/D.
        q = level_id[rows].max(axis=1)
        L = levels[q]
        cell = (q[:, None], rows)

        # At (L-4)/D: one branch negative and a positive centroid pivot.
        # At L/D at least one eigenvalue still exceeds the shift since R>r.
        ok_low = ((low_neg[cell].sum(axis=1) == 1) &
                  (low_h[cell].sum(axis=1) + len(p) <= (L-4)*(S//D)))

        # At (L+6)/D: all branches positive and a negative centroid pivot.
        # Already at (L+2)/D at most one eigenvalue exceeds the shift.
        ok_high = high_h[cell].sum(axis=1) > (L+6)*(S//D)
        passed_low += int(ok_low.sum())
        passed_high_only += int((ok_high & ~ok_low).sum())
        near.extend(map(tuple, rows[~(ok_low | ok_high)].tolist()))

assert total == 14828074 == passed_low + passed_high_only + len(near)
assert len(near) == len(set(near))
print("centroid census by largest branch size 1..11:", by_largest[1:])
print("total, low certificates, additional high certificates, to refine:",
      total, passed_low, passed_high_only, len(near), flush=True)

comets = {}
for k in range(11):
    ell = 23 - 2*k
    j = lookup[(0,)*k]
    for _ in range((ell-1)//2 - 1):
        j = lookup[(j,)]
    comets.setdefault((j, j), []).append(k)
assert len(comets) == 10

def edges(T):
    out = []
    def visit(v, kids):
        for j in kids:
            w = len(out) + 1
            out.append((v, w))
            visit(w, children[j])
    visit(0, T)
    assert len(out) == 22
    return out

near = set(near)
bounds, unscreened = {}, set()
for T in sorted(near | comets.keys()):
    a, b = (odd_below(T, rank, F) for rank in (1, 2))
    bounds[T] = (a-b-2, a-b+2)
    # This is the least odd-grid shift above beta, so if it fails,
    # no other odd-grid shift can start a width-4/D certificate.
    z = odd_below(T, 2, D) + 2
    grid_pass = above(T, z, D) == above(T, z+4, D) == 1
    if not grid_pass:
        assert T in near
        unscreened.add(T)
    label = ("comet k=" + str(comets[T])) if T in comets else "noncomet"
    print(label, "centroid branches", T, "odd lower numerators for F*R,F*beta",
          (a, b), "strict F*gap interval", bounds[T],
          "grid certificate numerator", z if grid_pass else None)
    if T not in comets:
        print("edges:", edges(T))

print("exact grid exclusions:", total-len(unscreened),
      "unscreened noncomets:", len(unscreened-comets.keys()))
best_comet_lower = min(bounds[T][0] for T in comets)
for T in unscreened-comets.keys():
    if bounds[T][1] <= best_comet_lower:
        print("CERTIFIED COUNTEREXAMPLE:", edges(T), bounds[T], best_comet_lower)

best = min(bounds, key=lambda T: bounds[T][1])
other_lower = min([F//2048] + [v[0] for T, v in bounds.items() if T != best])
print("best tree:", edges(best), "comet parameters:", comets.get(best, []),
      "strict F*gap interval:", bounds[best],
      "strict lower bound for every other class, in F units:", other_lower,
      "unique minimum certified:", bounds[best][1] <= other_lower)
```
