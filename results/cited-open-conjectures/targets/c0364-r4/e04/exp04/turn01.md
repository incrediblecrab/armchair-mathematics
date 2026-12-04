```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, permutations, product
from operator import mul

@cache
def parts(n, total, ceiling):
    if n == 0:
        return ((),) if total == 0 else ()
    return tuple((v,) + tail
                 for v in range(min(total, ceiling), -1, -1)
                 for tail in parts(n - 1, total - v, v))

def scale(p, m):
    return tuple(m * x for x in p)

@cache
def strips(shape, k):
    # Remove a horizontal k-strip, leaving a shape with at most n-1 rows.
    target = sum(shape) - k
    return tuple(y for y in product(*(range(v, u + 1)
                                      for u, v in zip(shape, shape[1:])))
                 if sum(y) == target)

@cache
def kostka(shape, weight):
    if len(shape) == 1:
        return int(shape == weight)
    if any(sum(shape[:j]) < sum(weight[:j]) for j in range(1, len(shape))):
        return 0
    return sum(kostka(y, weight[1:]) for y in strips(shape, weight[0]))

@cache
def alternant(a):
    t = tuple(v + len(a) - 1 - i for i, v in enumerate(a))
    return tuple((p, (-1) ** sum(p[i] < p[j] for i in range(len(p))
                                 for j in range(i + 1, len(p))))
                 for p in permutations(t))

@cache
def lr(a, b, z):
    # Extract the z+Weyl-shift monomial of alternant(a+shift) * Schur(b).
    if any(w < max(u, v) for u, v, w in zip(a, b, z)):
        return 0
    if sum(a) + sum(b) != sum(z):
        return 0
    if not b[0]:
        return int(a == z)
    zz = tuple(v + len(z) - 1 - i for i, v in enumerate(z))
    ans = 0
    for p, sign in alternant(a):
        w = tuple(map(int.__sub__, zz, p))
        if min(w) >= 0 and max(w) <= b[0]:
            ans += sign * kostka(b, tuple(sorted(w, reverse=True)))
    assert ans >= 0
    return ans

assert lr((2, 1, 0), (2, 1, 0), (3, 2, 1)) == 2

@cache
def tiny_skew(rules):
    # All LR contents of a skew diagram of at most six cells.
    counts, word, hist = [0] * 4, [], Counter()
    def visit(i):
        if i == len(rules):
            hist[tuple(counts)] += 1
            return
        right, above = rules[i]
        lo = 0 if above < 0 else word[above] + 1
        hi = 3 if right < 0 else word[right]
        for j in range(lo, hi + 1):
            if j and counts[j] >= counts[j - 1]:
                continue
            word.append(j)
            counts[j] += 1
            visit(i + 1)
            counts[j] -= 1
            word.pop()
    visit(0)
    return tuple(hist.items())

@cache
def comps(n, k):
    if n == 1:
        return ((k,),)
    return tuple((i,) + t for i in range(k + 1) for t in comps(n - 1, k - i))

@cache
def removals(c, k):
    out = []
    for e in comps(len(c), k):
        eta = tuple(map(int.__sub__, c, e))
        if eta[-1] < 0 or any(x < y for x, y in zip(eta, eta[1:])):
            continue
        pos, rules = {}, []
        for i, (start, end) in enumerate(zip(eta, c)):
            for j in range(end, start, -1):
                rules.append((pos.get((i, j + 1), -1), pos.get((i - 1, j), -1)))
                pos[i, j] = len(rules) - 1
        out.append((eta, tiny_skew(tuple(rules))))
    return tuple(out)

@cache
def norm(p, dual):
    if dual:
        return tuple(p[0] - x for x in reversed(p))
    return tuple(x - p[-1] for x in p)

def catalog(n, d, upper):
    shapes = [t[::-1] for t in combinations_with_replacement(range(5), n)]
    bysize = defaultdict(list)
    for t in shapes:
        bysize[sum(t)].append(t)
    records = {}
    for x, y in product(shapes, repeat=2):
        for z in bysize[sum(x) + sum(y) + (-d if upper else d)]:
            # Both channels are invariant multiplicities with fourth factor rho.
            # Upper factors: A*, B*, C. Lower factors: a, b, c*.
            key = tuple(sorted((norm(x, upper), norm(y, upper), norm(z, not upper)),
                               key=lambda t: (sum(t), t)))
            if key not in records:
                records[key] = [0, (x, y, z)]
            records[key][0] += 1
            if (sum(z), z, x, y) < (sum(records[key][1][2]), records[key][1][2],
                                     records[key][1][0], records[key][1][1]):
                records[key][1] = (x, y, z)
    return records

@cache
def channels(key, d, m):
    p, q, r = key
    n = len(p)
    det, rem = divmod(sum(map(sum, key)) + d, n)
    assert rem == 0
    # Dualize r back to the output: [Schur(c)] Schur(q) Schur(p) Schur(rho).
    c = tuple(m * (det - x) for x in reversed(r))
    h = Counter()
    if c[-1] >= 0:
        a, b = scale(q, m), scale(p, m)
        for eta, skew in removals(c, d * m):
            v = lr(a, b, eta)
            if v:
                for rho, w in skew:
                    h[rho] += v * w
    return tuple(h[t] for t in parts(4, d * m, d * m))

def dot(u, v):
    return sum(map(mul, u, v))

def assemble(upper, lower, d):
    A, B, C = upper
    a, b, c = lower
    T = d + max(a[0], b[0], c[0])
    return (tuple(T + x for x in A) + a, tuple(T + x for x in B) + b,
            tuple(2*T + x for x in C) + c)

def direct(lam, mu, nu):
    # Independent LR-rule count on the actual concatenated skew diagram.
    n = len(lam)
    @cache
    def row(i, used, prev):
        if i == n:
            return int(used == mu)
        s, k = nu[i] - lam[i], i + 1
        if s < 0:
            return 0
        cap = [mu[j] - used[j] for j in range(k)]
        for j in range(1, k):
            cap[j] = min(cap[j], used[j-1] - used[j])
        suf = [0] * (k + 1)
        for j in reversed(range(k)):
            suf[j] = suf[j + 1] + cap[j]
        if suf[0] < s:
            return 0
        x = [0] * n
        def fill(j, left, above):
            if j == k:
                if left:
                    return 0
                return row(i + 1, tuple(map(int.__add__, used, x)), tuple(x))
            hi = min(left, cap[j])
            if i:
                hi = min(hi, lam[i-1] - lam[i] + above - (s - left))
            ans = 0
            for v in range(max(0, left - suf[j+1]), hi + 1):
                x[j] = v
                ans += fill(j + 1, left - v, above + prev[j])
            return ans
        return fill(0, s, 0)
    result = row(0, (0,) * n, (0,) * n)
    row.cache_clear()
    return result

examples = {}
for d in (1, 2):
    tables = {(side, n): catalog(n, d, side) for side in (True, False) for n in (3, 4)}
    keys = {side: set().union(*(tables[side, n] for n in (3, 4)))
            for side in (True, False)}
    first = {k: channels(k, d, 1) for k in keys[True] | keys[False]}
    sig = {s: {first[k] for k in ks} for s, ks in keys.items()}
    matches = {(u, v) for u in sig[True] for v in sig[False] if dot(u, v) == 3}
    active = {True: {u for u, v in matches}, False: {v for u, v in matches}}
    print("slack", d, "base-matching channel-vector pairs", len(matches), flush=True)
    grouped = {}
    for (side, n), table in tables.items():
        g = {}
        for k, (count, rep) in table.items():
            if first[k] not in active[side]:
                continue
            s = (first[k], channels(k, d, 2), channels(k, d, 3))
            if s not in g:
                g[s] = [0, rep]
            g[s][0] += count
        grouped[side, n] = g
    for n, l in product((3, 4), repeat=2):
        hist = Counter()
        for u, (uc, ur) in grouped[True, n].items():
            for v, (vc, vr) in grouped[False, l].items():
                if (u[0], v[0]) not in matches:
                    continue
                pair = dot(u[1], v[1]), dot(u[2], v[2])
                hist[pair] += uc * vc
                triple = assemble(ur, vr, d)
                tag = (d, pair)
                score = (sum(triple[2]), n+l, triple)
                if tag not in examples or score < examples[tag][0]:
                    examples[tag] = score, triple, u, v
        print("ordered parameter tuples:", (d, n, l), dict(sorted(hist.items())), flush=True)

for (d, pair), (_, t, u, v) in sorted(examples.items()):
    print("slack", d, "triple", t, "channel products",
          [tuple(map(mul, a, b)) for a, b in zip(u, v)], flush=True)
    observed = tuple(direct(*(scale(p, m) for p in t)) for m in (1, 2, 3))
    print("direct LR", observed, "mismatch with both laws:",
          observed not in ((3, 5, 7), (3, 6, 10)), flush=True)
    assert observed == (3,) + pair
```
