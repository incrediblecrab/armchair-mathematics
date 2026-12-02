```python
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path
import gzip
import json
import tempfile

LIMIT = 37
START = (15, 12, 2, 1)

def partitions(n, top):
    if n == 0:
        yield ()
    else:
        for x in range(min(n, top), 0, -1):
            for rest in partitions(n - x, x):
                yield (x,) + rest

pnum = [1] + [0] * LIMIT
for x in range(1, LIMIT + 1):
    for n in range(x, LIMIT + 1):
        pnum[n] += pnum[n - x]

@cache
def types(n):
    ts = sorted(partitions(n, n), key=lambda t: (t[0] - t[-1], len(t), t))
    assert len(ts) == len(set(ts)) == pnum[n]
    return ts

def packing(t, arms):
    # The largest part t[0] is the hub block. Return a leg index for each other part.
    bad = set()
    def solve(i, caps):
        if i == len(t):
            return ()
        if (i, caps) in bad:
            return None
        x = t[i]
        seen = set()
        for j in sorted(range(4), key=caps.__getitem__):
            c = caps[j]
            if c < x or c in seen:
                continue
            seen.add(c)
            sub = solve(i + 1, caps[:j] + (c - x,) + caps[j+1:])
            if sub is not None:
                return (j,) + sub
        bad.add((i, caps))
        return None
    return solve(1, arms)

def verify(t, arms, assignment):
    assert len(t) == 1 + len(assignment)
    used = [0] * 4
    for x, j in zip(t[1:], assignment):
        assert 0 <= j < 4
        used[j] += x
    assert all(u <= c for u, c in zip(used, arms))
    assert 1 + sum(c - u for u, c in zip(used, arms)) == t[0]

@cache
def tail(s):
    # Ordered components on s leg vertices outside the hub block:
    # (number of even components, size of unique odd component or zero).
    if s == 0:
        return {(0, 0): 1}
    out = Counter()
    for x in range(2, s + 1):
        for (j, o), count in tail(s - x).items():
            if x % 2 == 0:
                out[j + 1, o] += count
            elif not o:
                out[j, x] += count
    return out

def cut_certificate(arms):
    # Each edge cut is uniquely described by the hub prefix on each leg
    # and an ordered composition of each remaining suffix.
    states = {(1, 0, 0): 1}
    for L in sorted(arms):
        nxt = Counter()
        for r in range(L + 1):
            for (q, u), b in tail(L - r).items():
                for (h, j, o), c in states.items():
                    if not (o and u):
                        nxt[h + r, j + q, o + u] += b * c
        states = nxt
    k = (1 + sum(arms) - 3) // 2
    W = [0] * (k + 1)
    for (h, j, o), c in states.items():
        if h % 2 == 0 and o:
            W[j + 1] += o * c
        elif h >= 3 and h % 2 and not o:
            W[j] += h * c
    coeff = (-1)**k * sum((-2)**j * v for j, v in enumerate(W))
    return coeff, W

family = sorted(
    ((2*d + 1, 2*b, 2*a, 1)
     for a in range(1, LIMIT)
     for b in range(a, LIMIT)
     for d in range(a + b, (LIMIT - 3)//2 - a - b + 1)),
    key=lambda L: (L != START, sum(L), L)
)
assert family[0] == START
outdir = Path(tempfile.mkdtemp(prefix="spider-packings-", dir="."))
summary = defaultdict(lambda: [0, 0])
winners, mismatches = [], []
for arms in family:
    n = 1 + sum(arms)
    coeff, W = cut_certificate(arms)
    predicted = 7 + 4*((arms[0]-1)//2 - arms[1]//2 - arms[2]//2)
    if coeff != predicted:
        mismatches.append((arms, coeff, predicted))
    good, missing = [], []
    for t in types(n):
        w = packing(t, arms)
        if w is None:
            missing.append(t)
            if arms != START:
                break
        else:
            verify(t, arms, w)
            good.append((t, w))
    summary[n][0] += 1
    if not missing:
        assert len(good) == pnum[n]
        winners.append((arms, coeff))
        summary[n][1] += 1
    if arms == START or not missing:
        path = outdir / ("-".join(map(str, arms)) + ".jsonl.gz")
        with gzip.open(path, "wt", encoding="ascii") as f:
            for t, w in good:
                f.write(json.dumps([t, w], separators=(",", ":")) + "\n")
        print("FULL", arms, "n", n, "realized", len(good), "/", pnum[n],
              "missing", len(missing), "first_missing", missing[:3],
              "coefficient", coeff, "W", W, "packings", str(path), flush=True)
    else:
        print("REJECT", arms, "missing", missing[0])
print("BY_ORDER (n, tested, CPET)", [(n, *v) for n, v in sorted(summary.items())])
print("TOTAL", len(family), "CPET_AND_COEFFICIENT", winners)
print("COEFFICIENT_FORMULA_MISMATCHES", mismatches)
```
