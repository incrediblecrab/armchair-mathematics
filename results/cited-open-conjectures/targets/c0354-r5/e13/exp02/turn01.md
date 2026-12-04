```python
from math import comb
import numpy as np

def profiles(m=1, chosen=(31,)):
    if m == 16:
        yield tuple(sorted(chosen))
        return
    for x in (m, 31 ^ m):
        if all(x & y for y in chosen):
            yield from profiles(m + 1, chosen + (x,))

rules = list(profiles())
assert len(rules) == len(set(rules)) == 81

pc = np.fromiter(map(int.bit_count, range(1 << 21)), dtype=np.uint8)
def L(a, r):
    return sum(comb(a, j) for j in range(r + 1))

def experiment(s, p, q):
    n = p + s + q
    h, e = divmod(s, 2)
    full = (1 << (h + 1)) - 1
    P = [(1 << e) * L(p + 2*i, i) * L(q + 2*(h-i), h-i)
         for i in range(h + 1)]
    M = max(P)
    gh = np.zeros(full + 1, dtype=np.int64)
    for lo in range(0, 1 << n, 1 << 16):
        F = np.arange(lo, min(lo + (1 << 16), 1 << n), dtype=np.uint32)
        g = np.zeros(len(F), dtype=np.int64)
        for i in range(h + 1):
            a = p + 2*i
            # At odd slack, bit a (zero-based) is free for this split.
            left_ok = pc[F & ((1 << a) - 1)] >= p + i
            right_ok = pc[F >> (a + e)] <= h - i
            g |= (left_ok & right_ok).astype(np.int64) << i
        gh += np.bincount(g, minlength=full + 1)
    gh = gh.tolist()
    assert sum(gh) == 1 << n
    assert P == [sum(v for g, v in enumerate(gh) if g & (1 << i))
                 for i in range(h + 1)]

    deficits, mixed_deficits = [], []
    for k in range(h - 3):
        H = [0] * 32
        common = [full] * 32
        for g, v in enumerate(gh):
            if v:
                m = (g >> k) & 31
                H[m] += v
                common[m] &= g
        scores = []
        for rule in rules:
            shared = full
            for m in rule:
                shared &= common[m]
            scores.append((sum(H[m] for m in rule), shared, rule))
        best = max(v for v, _, _ in scores)
        mixed = max(v for v, shared, _ in scores if shared == 0)
        deficits.append(M - best)
        mixed_deficits.append(M - mixed)
        if best > M:
            rule = next(r for v, _, r in scores if v == best)
            print("COUNTEREXAMPLE:", dict(n=n, p=p, q=q, splits=list(range(k, k+5)),
                  products=P, selected_masks=rule, histogram=H, size=best))
        elif s == 12 and p == q == 2 and k == 1:
            rule = next(r for v, shared, r in scores if v == mixed and shared == 0)
            print("Central-window mixed example:", dict(splits=list(range(k, k+5)),
                  selected_mask_counts=[(m, H[m]) for m in rule], size=mixed))
    print((s, p, q), "M =", M, "best product indices =", [i for i,v in enumerate(P) if v == M],
          "window deficits =", deficits, "no-common-split deficits =", mixed_deficits)

print("Deficits are literal-set counts versus the best product over ALL splits.")
print("Entry k uses splits k,...,k+4, starting at k=0. Mask bit j means split k+j.")
for s in range(12, 16):
    for p, q in ((2, 2), (2, 3), (3, 3)):
        experiment(s, p, q)
```
