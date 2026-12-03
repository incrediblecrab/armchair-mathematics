```python
from collections import Counter
import numpy as np

def screen(n, h, expected):
    seen = {0}
    cycles = []
    for a in range(1, n):
        if a in seen:
            continue
        c = []
        b = a
        while b not in seen:
            seen.add(b)
            c.append(b)
            b = h * b % n
        assert b == a
        cycles.append(c)

    f = [0] * n
    def enumerate_f(i=0, used=0):
        if i == len(cycles):
            yield f
            return
        src = cycles[i]
        for j, dst in enumerate(cycles):
            if (used >> j) & 1 or len(dst) != len(src):
                continue
            for k in range(len(dst)):
                for a, b in zip(src, dst[k:] + dst[:k]):
                    f[a] = b
                yield from enumerate_f(i + 1, used | (1 << j))

    X = np.arange(n)
    D = (X[:, None] - X[None, :]) % n
    counts = dict(generated=0, latin=0, right_distributive=0, medial=0, nonmedial=0)
    linear_slopes = []
    congruences = Counter()
    survivors = []
    for values in enumerate_f():
        counts["generated"] += 1
        if len({(t - b) % n for t, b in enumerate(values)}) != n:
            continue
        counts["latin"] += 1
        F = np.array(values)
        T = (X[None, :] + F[D]) % n
        # Translation reduces right distributivity to the case z = 0.
        if not np.array_equal(F[T], T[F[:, None], F[None, :]]):
            continue
        counts["right_distributive"] += 1
        if np.array_equal(F, F[1] * X % n):
            linear_slopes.append(int(F[1]))
        # Translation reduces mediality to w = 0. M[x,y,z] = (x*y)*(z*0).
        M = T[T[:, :, None], F[None, None, :]]
        if np.array_equal(M, M.swapaxes(1, 2)):
            counts["medial"] += 1
            continue
        counts["nonmedial"] += 1
        qs = tuple(q for q in (3, n // 3) if np.array_equal(F % q, F[X % q] % q))
        congruences[qs] += 1
        survivors.append(tuple(values[c[0]] for c in cycles))

    assert counts["generated"] == expected
    assert counts["medial"] + counts["nonmedial"] == counts["right_distributive"]
    print(f"(n,h)=({n},{h}); nonzero cycles (start,length):",
          [(c[0], len(c)) for c in cycles])
    print(counts)
    print("linear slopes among right-distributive tables:", sorted(linear_slopes))
    print("nonmedial counts by congruence moduli:", dict(congruences))
    print("nonmedial f signatures (images of cycle starts), first 32:", survivors[:32])

screen(51, 5, 49152)
screen(57, 2, 69984)
```
