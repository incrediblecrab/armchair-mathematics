```python
from itertools import combinations
import numpy as np

q = 37
u = np.arange(q)
symbols = np.arange(q + 1)  # 37 represents infinity
H = sorted({pow(x, 4, q) for x in range(1, q)})
aff = np.array([list((h*u + c) % q) + [q] for h in H for c in range(q)])
aff_inv = np.argsort(aff, axis=1)
rows = np.arange(len(aff))[:, None]
assert len(H) == 9 and H[0] == 1

survivors = {1: [], 2: []}
for name, P in [
    ("x^5", np.array([pow(x, 5, q) for x in range(q)])),
    ("(x^5+1)^5", np.array([pow(pow(x, 5, q) + 1, 5, q) for x in range(q)])),
]:
    assert np.array_equal(np.sort(P), u)

    # A missing slope a^{-1} means zero agreements with this translation,
    # even before deleting the finite arrow d -> 0.
    slopes = {
        c: set(map(int, (P[(u+c) % q] - P) * pow(c, -1, q) % q))
        for c in range(1, 19)
    }
    common = set.intersection(*slopes.values())
    cuts = next(C for k in range(1, 19) for C in combinations(slopes, k)
                if set.intersection(*(slopes[c] for c in C)) == common)
    remaining = set(range(1, q))
    print(name, "unpunctured slope certificate: shift, remaining inverse multipliers")
    for c in cuts:
        remaining &= slopes[c]
        print(c, sorted(remaining))

    for d in (1, 2):
        tested = cycle_ok = translation_ok = internal_ok = 0
        best_translation = best_internal = -1
        for a in range(1, q):
            for b in range(4):
                tested += 1
                T = a * (P[(u+b) % q] - P[(d+b) % q]) % q
                assert T[d] == 0
                g = np.r_[T, 0]
                g[d] = q
                assert np.array_equal(np.sort(g), symbols)
                if np.any(g[g] == symbols):
                    continue
                cycle_ok += 1

                conjugates = aff[rows, g[aff_inv]]
                orbit = np.vstack((conjugates, np.argsort(conjugates, axis=1)))
                assert len(np.unique(orbit, axis=0)) == 666
                agreements = np.count_nonzero(orbit == g, axis=1)
                translations = agreements[1:q]  # h=1, c=1,...,36
                t = int(np.count_nonzero(translations == 1))
                best_translation = max(best_translation, t)
                translation_ok += int(t == 36)

                exceptional = (np.all(orbit == g, axis=1) |
                               np.all(orbit == np.argsort(g), axis=1))
                assert np.count_nonzero(exceptional) == 2
                n = int(np.count_nonzero(agreements[~exceptional] == 1))
                best_internal = max(best_internal, n)
                if n == 664:
                    internal_ok += 1
                    survivors[d].append(((name, d, a, b), g, orbit))

        print(name, "d =", d, "tested / no short cycles / translation-pass / internal-pass:",
              tested, cycle_ok, translation_ok, internal_ok,
              "; best among cycle-valid: translations /36, internal /664:",
              best_translation, best_internal)

pairs = []
for key1, g1, orbit1 in survivors[1]:
    for key2, g2, orbit2 in survivors[2]:
        if np.all(np.count_nonzero(orbit2 == g1, axis=1) == 1):
            pairs.append((key1, key2))
print("Internally valid seeds by d:", {d: [r[0] for r in v] for d, v in survivors.items()})
print("Compatible pairs:", pairs)
```
