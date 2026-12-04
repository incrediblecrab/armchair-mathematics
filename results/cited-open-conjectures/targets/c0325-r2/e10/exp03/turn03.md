```python
from itertools import combinations
from functools import cache
from math import comb
from collections import Counter

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

@cache
def partitions(x):
    # Store only nonsingleton classes. Every partition occurs exactly once.
    if not x:
        return ((),)
    v = x & -x
    rem = x ^ v
    out = list(partitions(rem))
    y = rem
    while y:
        out.extend((v | y,) + p for p in partitions(rem ^ y))
        y = (y - 1) & rem
    return tuple(out)

@cache
def pairbits(n, x):
    return sum(1 << j for j, (u, v) in enumerate(combinations(range(n), 2))
               if (x >> u) & (x >> v) & 1)

@cache
def opts(n, x):
    return tuple((p, sum(pairbits(n, g) for g in p)) for p in partitions(x))

def profiles(a, b):
    # Decone h. A red pair is parallel or meets on exactly one blue.
    # For any witness, different crossing groups on it are disjoint.
    # Every blue is required to witness a finite red crossing.
    E = (1 << a) - 1
    full = pairbits(a, E)
    bins = sorted((p, m) for p, m in opts(a, E) if p)
    def visit(lo, left, need, chosen):
        if left.bit_count() < need:
            return
        if not need:
            if not left:
                yield chosen
            return
        for j in range(lo, len(bins)):
            p, m = bins[j]
            if left & m == m:
                yield from visit(j + 1, left ^ m, need - 1, chosen + (p,))
    for hp, hm in opts(a, E):
        for bp in visit(0, full ^ hm, b, ()):
            yield hp, bp

def completions(a, b, hp, bp):
    E = (1 << b) - 1
    allpairs = pairbits(b, E)
    avail = [E ^ sum(1 << j for j, p in enumerate(bp)
                     if any(g >> i & 1 for g in p)) for i in range(a)]
    choices = [[(p, m) for p, m in opts(b, x) if p] for x in avail]
    order = sorted(range(a), key=lambda i: len(choices[i]))
    if not choices[order[0]]:
        return
    parallel = {m: p for p, m in opts(b, E)}
    sel = [None] * a
    H = 1 << (a + b)
    fixed = [H | g for g in hp] + [
        g | (1 << (a + j)) for j, p in enumerate(bp) for g in p]
    def visit(k, left):
        if k == a:
            if left in parallel:
                yield tuple(sorted(fixed + [H | (g << a) for g in parallel[left]]
                                   + [(1 << i) | (g << a)
                                      for i, p in enumerate(sel) for g in p]))
            return
        i = order[k]
        for p, m in choices[i]:
            if left & m == m:
                sel[i] = p
                yield from visit(k + 1, left ^ m)
    yield from visit(0, allpairs)

@cache
def submasks(n):
    return tuple(sum(1 << i for i in s)
                 for k in range(n, 2, -1) for s in combinations(range(n), k))

def obstruction(n, lines):
    # On a nonpencil subfamily, Melchior requires
    # t2 - 3 - sum_{j>=4}(j-3)t_j >= 0.
    for S in submasks(n):
        k = S.bit_count()
        sizes = [(g & S).bit_count() for g in lines]
        if k in sizes:
            continue
        t = Counter(j for j in sizes if j >= 3)
        t[2] = comb(k, 2) - sum(comb(j, 2) * v for j, v in t.items())
        deficit = 3 + sum((j - 3) * t[j] for j in t if j >= 4) - t[2]
        if deficit > 0:
            return k, S, dict(sorted(t.items())), deficit
    return None

for a, b in ((4, 4), (4, 5), (4, 6)):
    n = 1 + a + b
    counts, examples = Counter(), {}
    for hp, bp in profiles(a, b):
        counts["red_profiles"] += 1
        for lines in completions(a, b, hp, bp):
            counts["complete"] += 1
            # Verify distinct recorded projective vertices have at most one
            # common line and both colors really do have the claimed witnesses.
            assert all((u & v).bit_count() <= 1 for u, v in combinations(lines, 2))
            R, B, H = (1 << a) - 1, ((1 << b) - 1) << a, 1 << (a+b)
            for c, opp in ((R, B), (B, R)):
                for i in bits(c):
                    assert any(g & (1 << i) and not g & H and
                               (g & opp).bit_count() >= 2 for g in lines)
            ob = obstruction(n, lines)
            key = ("first_failure_size", ob[0]) if ob else "survives"
            counts[key] += 1
            examples.setdefault(key, (lines, ob))
    print("sizes", (1, a, b), "counts", dict(counts), "examples", examples, flush=True)
```
