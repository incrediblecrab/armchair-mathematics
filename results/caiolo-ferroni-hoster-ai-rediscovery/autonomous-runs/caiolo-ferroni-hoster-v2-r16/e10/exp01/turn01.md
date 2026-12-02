```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb
from pathlib import Path
import pickle
import tempfile
import time

start = time.monotonic()
points = range(1, 32)
FULL = (1 << 31) - 1
bit = [0] + [1 << (p - 1) for p in points]
hyper = [sum(bit[p] for p in points if not ((p & h).bit_count() & 1))
         for h in points]
incident = [()] + [tuple(i for i, H in enumerate(hyper) if H & bit[p])
                   for p in points]

def colors(s):
    # Base-16 digits record counts of incident hyperplanes of each color.
    # A point has 15 incident hyperplanes, so there is no carry.
    w = [1 << (4 * (s & H).bit_count()) for H in hyper]
    return (-1,) + tuple(2 * sum(w[i] for i in incident[p]) + bool(s & bit[p])
                         for p in points)

def basis_plan(c):
    span = (0,)
    plan = []
    for _ in range(5):
        cells = defaultdict(list)
        for p in points:
            if p not in span:
                cells[tuple(c[p ^ a] for a in span)].append(p)
        pattern = min(cells, key=lambda x: (len(cells[x]), x))
        p = cells[pattern][0]
        plan.append(pattern)
        span += tuple(p ^ a for a in span)
    return plan

def isomorphic(plan, c):
    # Images of a basis determine the point labels and, contragrediently,
    # the hyperplane labels. Verify every point color, including membership.
    cells = defaultdict(list)
    for p in points:
        cells[c[p]].append(p)
    def extend(i, span):
        pattern = plan[i]
        for p in cells[pattern[0]]:
            if p in span:
                continue
            image = tuple(p ^ a for a in span)
            if any(c[q] != v for q, v in zip(image, pattern)):
                continue
            if i == 4 or extend(i + 1, span + image):
                return True
        return False
    return extend(0, (0,))

levels, sizes, down = [[0]], [[1]], [[{}]]
for k in range(1, 32):
    incoming = defaultdict(Counter)
    for j, s in enumerate(levels[-1]):
        left = FULL ^ s
        while left:
            b = left & -left
            left ^= b
            incoming[s | b][j] += 1
    reps, buckets, ups = [], defaultdict(list), []
    for s in sorted(incoming):
        c = colors(s)
        bucket = buckets[tuple(sorted(c[1:]))]
        for i, plan in bucket:
            if isomorphic(plan, c):
                break
        else:
            i = len(reps)
            reps.append(s)
            ups.append(Counter())
            bucket.append((i, basis_plan(c)))
        ups[i].update(incoming[s])
    mass, deletions = [], []
    for u in ups:
        edges = {j: multiplicity * sizes[-1][j] for j, multiplicity in u.items()}
        total = sum(edges.values())
        assert total % k == 0
        n = total // k
        assert all(e % n == 0 for e in edges.values())
        d = {j: e // n for j, e in edges.items()}
        assert sum(d.values()) == k
        mass.append(n)
        deletions.append(d)
    assert sum(mass) == comb(31, k)
    assert all(9999360 % n == 0 for n in mass)
    levels.append(reps)
    sizes.append(mass)
    down.append(deletions)

assert [len(z) for z in levels] == [len(z) for z in reversed(levels)]
print("Orbit counts k=0..31:", [len(z) for z in levels])
print("Total orbits:", sum(map(len, levels)), "total checked mass:", sum(map(sum, sizes)))

checkpoint = Path(tempfile.mkdtemp(prefix="pg42-chow-")) / "orbits.pkl"
with checkpoint.open("xb") as f:
    pickle.dump((levels, sizes, down), f)
print("Checkpoint:", checkpoint, flush=True)

def elements(s):
    while s:
        b = s & -s
        yield b.bit_length()
        s ^= b

sub = [{0}]
for r in range(1, 6):
    nxt = set()
    for a in sub[-1]:
        v = (0, *elements(a))
        for p in elements(FULL ^ a):
            nxt.add(a | sum(bit[p ^ q] for q in v))
    sub.append(nxt)
assert list(map(len, sub)) == [1, 31, 155, 155, 31, 1]
amb = [f for layer in sub for f in sorted(layer)]
rk = [r for r, layer in enumerate(sub) for f in layer]
lo = [[j for j in range(i) if amb[j] & amb[i] == amb[j]] for i in range(len(amb))]
hi = [[] for _ in amb]
for i, lower in enumerate(lo):
    for j in lower:
        hi[j].append(i)
lines_in = [[j for j in low if rk[j] == 2] for low in lo]

def primal(s):
    seen = set()
    active = []
    for i, a in enumerate(amb):
        f = s & a
        if f not in seen:
            seen.add(f)
            active.append(i)  # first ambient subspace is the span of f
    if active[-1] != len(amb) - 1:
        return None
    bot, top = [0] * len(amb), [0] * len(amb)
    bot[0] = top[-1] = 1
    for i in active[1:]:
        bot[i] = -sum(bot[j] for j in lo[i])
    for i in reversed(active[:-1]):
        top[i] = -sum(top[j] for j in hi[i])
    W = [0] * 6
    W13 = 0
    for i in active:
        W[rk[i]] += abs(bot[i] * top[i])
        if rk[i] == 3:
            pair_mu = sum((amb[j] & s).bit_count() for j in lines_in[i] if bot[j])
            pair_mu -= (amb[i] & s).bit_count()
            W13 += pair_mu * abs(top[i])
    A, w1, w2, w3 = W[:4]
    B, C = w1 + w2 + w3 - 3*A, W13 - w1 - w3 + A
    return (A, w1, w2, w3, W13, B, C)

best = {}
failures = []
spanning = [0] * 32
for k, layer in enumerate(levels):
    for s in layer:
        v = primal(s)
        if v is None:
            continue
        spanning[k] += 1
        A, w1, w2, w3, w13, B, C = v
        margin, disc = w1*w3 - A*w13, B*B - 4*A*C
        for name, value in (("flag gap", margin), ("discriminant", disc),
                            ("flag ratio", Fraction(w1*w3, A*w13)),
                            ("discriminant ratio", Fraction(B*B, 4*A*C) if C else None)):
            if value is not None and (name not in best or value < best[name][0]):
                best[name] = (value, list(elements(s)), v)
        if min(margin, disc, A, B, C) < 0:
            failures.append((list(elements(s)), v, margin, disc))
print("Rank-five orbits by size:", spanning, "total:", sum(spanning))
print("Extrema: value, columns as five-bit integers, (A,W1,W2,W3,W13,B,C)")
for name, record in best.items():
    print(name, record)
print("Primal flags/discriminant/sign failures:", len(failures), failures[:5])
print("Full PG:", primal(FULL), "elapsed seconds:", round(time.monotonic()-start, 2))
```
