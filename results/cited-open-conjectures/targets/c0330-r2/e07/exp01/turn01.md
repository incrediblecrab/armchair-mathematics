```python
from itertools import combinations, permutations, product
from functools import cache
from collections import Counter, defaultdict

def bit(i, j):
    if i > j:
        i, j = j, i
    return 1 << (j * (j - 1) // 2 + i)

def mask(edges):
    return sum(bit(i, j) for i, j in edges)

pairs = [(i, j) for j in range(21) for i in range(j)]

def bits(a):
    while a:
        b = a & -a
        yield b
        a ^= b

def endpoints(b):
    return pairs[b.bit_length() - 1]

# Compute the benchmark directly. A connected P4-free graph is a star
# (including K1 and K2) or a triangle.
paths9 = [mask(zip(p, p[1:])) for p in permutations(range(9), 4) if p[0] < p[-1]]
types = [(j, False) for j in range(1, 10)] + [(3, True)]
bench = Counter()

def benchmark(start=0, used=0, g=0):
    if used == 9:
        repairs = 0
        for path in paths9:
            missing = path & ~g
            assert missing
            if missing.bit_count() == 1:
                repairs |= missing
        if (repairs | g).bit_count() == 36:
            bench[g.bit_count()] += 1
        return
    for i in range(start, len(types)):
        j, triangle = types[i]
        if used + j <= 9:
            add = mask((used, v) for v in range(used + 1, used + j))
            if triangle:
                add |= bit(used + 1, used + 2)
            benchmark(i, used + j, g | add)

benchmark()
J = 36 - min(bench)
print("P4-saturated component multisets on 9 vertices by edge count:", sorted(bench.items()))
print("sat(9,P4), J:", min(bench), J)
assert J == 30

@cache
def omissions(n):
    full = (1 << (n * (n - 1) // 2)) - 1
    incident = [mask((i, j) for j in range(n) if i != j) for i in range(n)]
    return [(full & ~(incident[a] | incident[b] | incident[c] | incident[d] | incident[e]),
             (a, b, c, d, e))
            for a, b, c, d, e in combinations(range(n), 5)]

@cache
def fits(f):
    m = f.bit_count()
    if m <= 2:
        return True
    if m != 3:
        return False
    degrees = Counter(v for b in bits(f) for v in endpoints(b))
    return sorted(degrees.values()) == [1, 1, 2, 2]

def test(n, f):
    witnesses = {}
    for keep, omitted in omissions(n):
        residual = f & keep
        if residual.bit_count() > 4:
            continue
        if fits(residual):
            return None
        for e in bits(residual):
            if e not in witnesses and fits(residual ^ e):
                witnesses[e] = omitted
    return witnesses

@cache
def labels(D, swap, matching):
    perms = [p for p in permutations(range(6))
             if all(tuple(sorted((p[i], p[j]))) in D for i, j in D)]
    pools = [(1, 2) if matching else
             tuple(t for t in range(4) if t.bit_count() <= sum(i in e for e in D))
             for i in range(6)]
    seen, reps = set(), []
    flip = (0, 2, 1, 3)
    for lab in product(*pools):
        if lab in seen:
            continue
        reps.append(lab)
        for p in perms:
            image = tuple(lab[i] for i in p)
            seen.add(image)
            if swap:
                seen.add(tuple(flip[t] for t in image))
    return reps

rows = defaultdict(lambda: [0, 0, -1, 0])
first_survivor = {}

def examine(family, n, D, B_edges, targets, lab):
    core = [(i, j) for i, j in combinations(range(7), 2)
            if (i - 1, j - 1) not in D]
    cross = [(i + 1, t) for i, a in enumerate(lab)
             for h, t in enumerate(targets) if a & (1 << h)]
    edges = core + B_edges + cross
    m = len(edges)
    if not J < m <= 33:
        return
    degrees = Counter(v for edge in edges for v in edge)
    if len(degrees) != n or max(degrees.values()) != 6:
        return
    f = mask(edges)
    assert f.bit_count() == m
    row = rows[family, n - 9, m]
    row[0] += 1
    w = test(n, f)
    if w is None:
        return
    row[1] += 1
    row[2] = max(row[2], len(w))
    if len(w) == m:
        row[3] += 1
        first_survivor.setdefault(family, (n, f, w))

Ds = [(), ((0, 1),), ((0, 1), (0, 2)), ((0, 1), (2, 3))]
for central_edge in range(2):
    for p in range(7):
        for q in range(p + 1):
            for t in range(7 - p):
                if p + t + central_edge > 6:
                    continue
                n = 9 + p + q + t
                if not 4 <= n - 9 <= 12:
                    continue
                B = [(7, 8)] if central_edge else []
                for i, a in enumerate([1] * p + [2] * q + [3] * t, 9):
                    B.extend((v, i) for h, v in enumerate((7, 8)) if a & (1 << h))
                if len(B) < 4:
                    continue
                covers = [C for C in combinations(range(7, n), 2)
                          if all(i in C or j in C for i, j in B)]
                if covers != [(7, 8)]:
                    continue
                for D in Ds:
                    for lab in labels(D, p == q, False):
                        examine("unique", n, D, B, (7, 8), lab)

D = ((0, 1), (2, 3), (4, 5))
for h in range(3):
    # c=7 has six B-neighbors, exactly h of them in {u=8,v=9}.
    n = 16 - h
    B = [(8, 9)] + [(7, v) for v in list(range(8, 8 + h)) + list(range(10, n))]
    assert len(B) == 7
    for lab in labels(D, h != 1, True):
        examine("nonunique", n, D, B, (8, 9), lab)

print("family s m : rooted representatives, copy-free, max repaired (-1 if none), saturated")
for key, row in sorted(rows.items()):
    print(*key, ":", *row)
print("aggregate by family and m:")
for family, m in sorted({(f, m) for f, s, m in rows}):
    r = [v for (f, s, j), v in rows.items() if f == family and j == m]
    print(family, m, ":", sum(x[0] for x in r), sum(x[1] for x in r),
          max(x[2] for x in r), sum(x[3] for x in r))

for family, (n, f, w) in first_survivor.items():
    print("SURVIVOR", family, "s,k,n =", n - 9, 4, n)
    print("F edges:", [endpoints(e) for e in bits(f)])
    hist = Counter((f & keep).bit_count() for keep, R in omissions(n))
    print("residual edge histogram before repair:", sorted(hist.items()))
    for e, R in sorted(w.items()):
        retained = sorted(set(range(n)) - set(R))
        live = {v for b in bits(f ^ e) if not set(endpoints(b)).intersection(R)
                for v in endpoints(b)}
        four = sorted(live) + [v for v in retained if v not in live][:4-len(live)]
        path = next(p for p in permutations(four) if not (mask(zip(p, p[1:])) & (f ^ e)))
        print("repair", endpoints(e), "omit", R, "host path", path)
```
