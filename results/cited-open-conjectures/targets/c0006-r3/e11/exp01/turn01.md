```python
from itertools import combinations, combinations_with_replacement, permutations, islice
from time import monotonic
import numpy as np

start = monotonic()
blue = np.array([[min(abs(a-b), 8-abs(a-b)) <= 2 for b in range(8)]
                 for a in range(8)], dtype=bool)
special = (2, 5, 7)

def scores(words):
    w = np.frombuffer(b"".join(words), dtype=np.uint8).reshape(len(words), -1)
    n = w.shape[1]
    R = np.ones_like(w)
    best = np.ones(len(w), dtype=np.uint8)
    for i in range(n-2, -1, -1):
        edge = blue[w[:, i:i+1], w[:, i+1:]]
        L = np.maximum.accumulate(np.where(edge, R[:, i+1:] + 1, 1), axis=1)
        np.maximum(best, L[:, -1], out=best)
        np.maximum(R[:, i+2:], (L[:, :-1] + 1) * edge[:, 1:], out=R[:, i+2:])
        R[:, i+1] = 1 + edge[:, 0]
    return best

def explicit_score(w):
    # Independent verifier: a path is built outside-in, fixing its next endpoint.
    from functools import cache
    @cache
    def left(i, j):
        return max([1] + [1 + right(i+1, h) for h in range(i+1, j+1)
                          if min(abs(w[i]-w[h]), 8-abs(w[i]-w[h])) <= 2])
    @cache
    def right(i, j):
        return max([1] + [1 + left(h, j-1) for h in range(i, j)
                          if min(abs(w[j]-w[h]), 8-abs(w[j]-w[h])) <= 2])
    return max(left(i, len(w)-1) for i in range(len(w)))

def insert(core, order, gaps):
    out = bytearray()
    last = 0
    for a, g in zip(order, gaps):
        out.extend(core[last:g])
        out.append(a)
        last = g
    out.extend(core[last:])
    return bytes(out)

def evaluate(core, order, gap_tuples):
    it = iter(gap_tuples)
    while batch := list(islice(it, 256)):
        if monotonic() - start > 240:
            raise TimeoutError
        words = [insert(core, order, g) for g in batch]
        yield from zip(batch, scores(words).tolist())

rng = np.random.default_rng(413)
checks = [rng.integers(0, 8, 13, dtype=np.uint8).tobytes() for _ in range(40)]
for w, score in zip(checks, scores(checks)):
    assert score == explicit_score(w)

def search(t, rev):
    base = bytes([0, 1])*t + bytes([3])*t + bytes([4, 6])*t
    core = base[::-1] if rev else base
    m, target = len(core), 2*t+2
    assert len(core)+3 == (5*(target-1)+1)//2
    if scores([core])[0] >= target:
        print(t, rev, "core already contains target", flush=True)
        return
    single = {}
    for a in special:
        single[a] = [g for (g,), s in evaluate(core, (a,), ((g,) for g in range(m+1)))
                     if s < target]
    pair = {}
    full_tests = 0
    if all(single.values()):
        for a, b in combinations(special, 2):
            for x, y in ((a, b), (b, a)):
                opts = ((g, h) for g in single[x] for h in single[y] if g <= h)
                pair[x, y] = {gh for gh, s in evaluate(core, (x, y), opts) if s < target}
            if not (pair[a, b] or pair[b, a]):
                break
        else:
            for a, b, c in permutations(special):
                opts = ((g, h, z) for g, h in sorted(pair[a, b]) for z in single[c]
                        if (g, z) in pair[a, c] and (h, z) in pair[b, c])
                for gaps, s in evaluate(core, (a, b, c), opts):
                    full_tests += 1
                    if s < target:
                        w = insert(core, (a, b, c), gaps)
                        red_tri = sum(not (blue[w[i], w[j]] or blue[w[i], w[k]] or
                                           blue[w[j], w[k]])
                                      for i, j, k in combinations(range(len(w)), 3))
                        exact = explicit_score(w)
                        assert red_tri == 0 and exact == s == 2*t+1
                        print("SURVIVOR", t, "word", "".join(map(str, w)),
                              "red triangles", red_tri, "left-start maximum", exact,
                              flush=True)
                        return w
    # An upper bound on the minimum for this seed, independent of the pruning.
    boundary = (0, 2*t, 3*t, m)
    sample = [insert(core, p, g) for p in permutations(special)
              for g in combinations_with_replacement(boundary, 3)]
    upper = int(scores(sample).min())
    print(t, "reverse" if rev else "forward", "excluded", (m+1)*(m+2)*(m+3),
          "singleton viable gaps", [len(single[a]) for a in special],
          "full DP tests", full_tests, "minimum in", (target, upper), flush=True)

try:
    for t in range(2, 25):
        if any(search(t, rev) is not None for rev in (False, True)):
            break
    else:
        print("SEED SEARCH COMPLETE: no survivor", flush=True)
except TimeoutError:
    print("Budget reached during", t, "; unfinished orientations are not excluded.", flush=True)
```
