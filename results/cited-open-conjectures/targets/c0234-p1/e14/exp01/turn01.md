```python
from itertools import combinations
from math import comb
from collections import Counter
import numpy as np

def compositions(n, r):
    for cuts in combinations(range(1, n), r - 1):
        yield tuple(b - a for a, b in zip((0,) + cuts, cuts + (n,)))

def canonical(u):
    # Even rotations start at a minority run. Reflection fixes run 0.
    v = u[:1] + u[:0:-1]
    return all(u <= t[i:] + t[:i]
               for t in (u, v) for i in range(0, len(u), 2))

def traces(words):
    z = np.asarray(words, dtype=np.int16)
    a = np.zeros((len(z), 24), dtype=np.int16)
    a[:, 0] = 1
    d = a.copy()
    b = np.zeros_like(a)
    c = np.zeros_like(a)
    for i in range(23):
        s = z[:, i:i+1]
        # Multiply on the right by [[X,s],[1,0]], constant coefficient first.
        na, nc = b.copy(), d.copy()
        na[:, 1:] += a[:, :-1]
        nc[:, 1:] += c[:, :-1]
        a, b, c, d = na % 3, (a*s) % 3, nc % 3, (c*s) % 3
    return (a + d) % 3

def replay(z):
    w = [1]
    for x in z[:-1]:
        w.append(pow((x*w[-1]) % 3, -1, 3))
    h = z[-1]*w[-1] % 3
    increments = w + [x*(pow(h, -1, 3) if j % 2 == 0 else h) % 3
                      for j, x in enumerate(w)]
    assert len(increments) == 46 and all(increments)
    L, R = [(0,)*43], [(0,)*43]
    for j, x in enumerate(increments):
        left = j % 2 == 0
        l, r = list(L[-1]), list(R[-1])
        new, fixed = (l, r) if left else (r, l)
        new[0] = (new[0] + x) % 3
        for i in range(2, 43):
            rhs = r[0]*l[i-2] if i % 4 >= 2 else l[0]*r[i-2]
            new[i] = (rhs - fixed[i]) % 3
            if left and i == 2:
                l[1] = l[2]
        (L if left else R).append(tuple(new))
    assert L[-1] == L[0] and R[-1] == R[0]
    results = []
    for k in (42, 41):
        ls, rs = ([v[:k+1] for v in side[:-1]] for side in (L, R))
        violations = 0
        for j, r in enumerate(rs):
            for l in (ls[j], ls[(j+1) % 23]):
                violations += int(l[1] != l[2]) + int(r[1] != 0)
                for i in range(2, k+1):
                    rhs = r[0]*l[i-2] if i % 4 >= 2 else l[0]*r[i-2]
                    violations += int((l[i] + r[i] - rhs) % 3 != 0)
        results.append((k, len(set(ls)), len(set(rs)), violations))
        assert results[-1] == (k, 23, 23, 0)
    return w, h, results

total = Counter()
for s in (4, 7, 10):
    for r in (3, 6, 9):
        if r > s:
            continue
        words = []
        raw = 0
        major = list(compositions(23-s, r))
        for a in compositions(s, r):
            for b in major:
                raw += 1
                u = tuple(x for pair in zip(a, b) for x in pair)
                if canonical(u):
                    words.append(tuple(x for i, t in enumerate(u)
                                       for x in [(2, 1)[i % 2]]*t))
        assert raw == comb(s-1, r-1)*comb(22-s, r-1)
        hits = 0
        depth = Counter()
        for start in range(0, len(words), 512):
            batch = words[start:start+512]
            tr = traces(batch)
            assert np.all(tr[:, 23] == 1) and not tr[:, ::2].any()
            assert not tr[:, [21, 19]].any()
            for word, row in zip(batch, tr):
                nz = np.flatnonzero(row[:23])
                depth[int(nz[-1]) if len(nz) else -1] += 1
                if not len(nz):
                    w, h, checks = replay(word)
                    hits += 1
                    print("REPLAYED Z =", word, "w =", w, "h =", h,
                          "(k,distinct L,distinct R,violations) =", checks)
        total.update(raw=raw, orbits=len(words), hits=hits)
        print("s,r =", (s, r), "compositions =", raw, "orbits =", len(words),
              "highest residual degree (-1 means hit) =", sorted(depth.items()))
print("TOTAL", dict(total))
```
