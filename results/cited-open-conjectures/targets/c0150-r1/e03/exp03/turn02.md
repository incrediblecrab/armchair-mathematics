```python
from collections import Counter
from functools import cache
from itertools import product
from math import factorial, prod

P = 998244353
POINTS = (3, 243)
COLS = [c for c in product("01", repeat=4) if c.count("1") == 2]
FLIP = str.maketrans("01", "10")

def complement(rows):
    return tuple(sorted(w.translate(FLIP) for w in rows))

def evaluator(q, n):
    inv = [0] + [pow(1 - pow(q, j, P), -1, P) for j in range(1, n + 1)]

    # All coefficients and accumulators are arbitrary-precision Python ints.
    # Channels 0..3 are omission counts; channel 4 is independent and untruncated.
    def mul(a, b):
        out = [[0] * (len(a[0]) + len(b[0]) - 1) for _ in range(5)]
        def accumulate(dst, u, v):
            for i, x in enumerate(u):
                if x:
                    for j, y in enumerate(v):
                        dst[i+j] += x*y
        for k in range(4):
            for i in range(k+1):
                accumulate(out[k], a[i], b[k-i])
        accumulate(out[4], a[4], b[4])
        return [[x % P for x in row] for row in out]

    def z(a):
        return [[0] + row for row in a]

    def integrate(b):
        assert all(row[0] == 0 and len(row) <= len(inv) for row in b)
        return tuple(sum(x*y for x, y in zip(row, inv)) % P for row in b)

    def edge(b, matched):
        s = integrate(b)
        constants = (0, *s[:3], s[4]) if matched else s
        return [[c] + [(-x) % P for x in row[1:]]
                for c, row in zip(constants, b)]

    leaf = [[0, 1], [0, 0], [0, 0], [0, 0], [0, 1]]
    mate = edge(leaf, True)

    @cache
    def arm(w):
        if not w:
            b = z(mate)
        elif w[0] == "1":
            b = z(mul(mate, arm(w[1:])))
        else:
            b = z(edge(z(arm(w[1:])), True))
        return edge(b, False)

    @cache
    def two(u, v):
        return mul(arm(u), arm(v))

    def evaluate(rows):
        if len(rows) == 4:
            arms = mul(two(*rows[:2]), two(*rows[2:]))
        else:
            assert len(rows) == 2
            arms = two(*rows)
        return integrate(z(mul(mate, arms)))
    return evaluate

def explicit_tree(rows):
    # Hub endpoints 0,1. Incoming edge always reaches the first endpoint.
    edges = [(0, 1, True)]
    n = 2
    for w in rows:
        parent = 0
        for bit in w + "-":
            edges.extend([(parent, n, False), (n, n+1, True)])
            parent = n if bit == "1" else n+1
            n += 2
    return n, edges

def direct_subsets(rows, q):
    n, edges = explicit_tree(rows)
    inv = [0] + [pow(1 - pow(q, j, P), -1, P) for j in range(1, n+1)]
    sums = [0]*5
    for mask in range(1 << len(edges)):
        parent = list(range(n))
        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x
        omitted = 0
        for i, (u, v, matched) in enumerate(edges):
            if mask >> i & 1:
                parent[find(u)] = find(v)
            elif matched:
                omitted += 1
        sizes = Counter(find(u) for u in range(n))
        val = (-1)**(mask.bit_count() % 2) * prod(inv[k] for k in sizes.values())
        sums[4] += val
        if omitted <= 3:
            sums[omitted] += val
    return tuple(x % P for x in sums)

for q in POINTS:
    small = ("01", "10")
    n, _ = explicit_tree(small)
    assert evaluator(q, n)(small) == direct_subsets(small, q)
print("All five channels agree with literal edge-subset enumeration on the 14-vertex control.", flush=True)

states = {("", "", "", "")}
for d in range(1, 7):
    states = {tuple(sorted(w+b for w, b in zip(rows, col)))
              for rows in states for col in COLS}
    assert sum(24 // prod(factorial(k) for k in Counter(r).values())
               for r in states) == 6**d
    if d < 3:
        continue
    pairs = sorted((r, complement(r)) for r in states if r < complement(r))
    fixed = sum(r == complement(r) for r in states)
    assert 2*len(pairs) + fixed == len(states)
    n = 8*d + 10
    print("depth/order/labeled/orbits/self-complementary/pairs:",
          d, n, 6**d, len(states), fixed, len(pairs), flush=True)
    full_survivors, triple_survivors = set(pairs), set(pairs)
    for q in POINTS:
        evaluate = evaluator(q, n)
        ft, tt = set(), set()
        fp = tp = 1
        for r, s in pairs:
            a, b = evaluate(r), evaluate(s)
            assert a[:3] == b[:3], (d, q, r, s, a, b)
            df, dt = (a[4]-b[4]) % P, (a[3]-b[3]) % P
            if df == 0:
                ft.add((r, s))
            if dt == 0:
                tt.add((r, s))
            fp = fp * df**2 % P
            tp = tp * dt**2 % P
            if d == 3:
                print("seed q, rows -> (omit0,omit1,omit2,omit3,full):",
                      q, r, a, s, b)
        print("q/full ties/omit3 ties/product full squared diffs/product omit3 squared diffs:",
              q, len(ft), len(tt), fp, tp, flush=True)
        full_survivors &= ft
        triple_survivors &= tt
    print("full survivors at both points:", sorted(full_survivors))
    print("omit3 survivors at both points:", len(triple_survivors), flush=True)
```
