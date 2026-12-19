```python
from itertools import product, combinations
from collections import Counter
import numpy as np

# A witness using only the two basis bodies propagates: multiply its
# counts by p for modulus pq. This works even if F is changed by qH,
# and respects both q-1 and q-2 caps at the new modulus.
def body_search(q, A, B, Fs):
    r = len(A)
    target = r*q
    bs = [b for b in product(*(range(v+1) for v in B))
          if 0 <= target-sum(b) <= sum(A)]
    bs.sort(key=lambda b: (sum((2*x-q)**2 for x in b), -sum(b), b))
    ids = np.arange(len(Fs))
    active = Fs
    for b in bs:
        t = np.zeros((len(ids), r), dtype=np.int16)
        for j, d in enumerate(b):
            if d:
                t += d*active[:, j, :]
        c = (-t) % q
        hit = c.sum(axis=1) == target-sum(b)
        for j, cap in enumerate(A):
            if cap < q-1:
                hit &= c[:, j] <= cap
        if hit.any():
            ids = ids[~hit]
            if not len(ids):
                break
            active = Fs[ids]
    return ids

def sweep(q, r, signs, A, B, name, test_intact=False):
    pairs = list(combinations(range(r), 2))
    powers = q**np.arange(len(pairs), dtype=np.int64)
    size = q**len(pairs)
    missing = Counter()
    intact_missing = 0
    failed_by_sparsity = Counter()
    first = []
    for diag in signs:
        for lo in range(0, size, 4096):
            codes = np.arange(lo, min(lo+4096, size))
            digits = ((codes[:, None] // powers) % q).astype(np.int16)
            Fs = np.zeros((len(codes), r, r), dtype=np.int16)
            for i, d in enumerate(diag):
                Fs[:, i, i] = d
            for j, (i, h) in enumerate(pairs):
                Fs[:, h, i] = digits[:, j]
            ids = body_search(q, A, B, Fs)
            missing[tuple(diag)] += len(ids)
            if len(ids):
                failed_by_sparsity.update(np.count_nonzero(digits[ids], axis=1).tolist())
                for i in ids[:max(0, 10-len(first))]:
                    first.append((diag, int(codes[i]), digits[i].tolist()))
                if test_intact:
                    intact_missing += len(body_search(q, [q-1]*r, [q-1]*r, Fs[ids]))
    print(name, "tested", len(signs)*size, "body failures", sum(missing.values()),
          "failure sparsities", sorted(failed_by_sparsity.items()),
          "failures by diagonal", [(d,x) for d,x in missing.items() if x],
          "first failures (diagonal, base-q code, shear digits)", first, flush=True)
    if test_intact:
        print("intact two-atom bodies: failures", intact_missing,
              "of", len(signs)*size, flush=True)

sweep(3, 5, [(-1,)*5], [2]*5, [2]*5, "ternary rank five")
sweep(3, 4, list(product((1,-1), repeat=4)), [2]*4, [2,2,2,1],
      "ternary rank four, before split term and closers")
sweep(4, 5, [(-1,)*5], [2,3,3,3,3], [3,3,3,3,2],
      "dyadic rank five, all mod-4 triangular shears, before spike", True)
```
