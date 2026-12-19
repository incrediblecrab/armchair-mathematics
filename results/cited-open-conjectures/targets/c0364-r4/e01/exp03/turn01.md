```python
from collections import Counter
from functools import cache
from itertools import accumulate, product
from math import comb

@cache
def contents(total, n, cap):
    if n == 1:
        return ((total,),) if 1 <= total <= cap else ()
    return tuple(
        (x,) + tail
        for x in range((total + n - 1) // n, min(cap, total - n + 1) + 1)
        for tail in contents(total - x, n - 1, x)
    )

@cache
def predecessors(r, strip_size):
    # Lemmas 4.5 and 4.9: remove the largest letter as a horizontal strip.
    target = sum(r) - strip_size
    return tuple(t for t in product(*(range(lo, hi + 1)
                                      for hi, lo in zip(r, r[1:])))
                 if sum(t) == target)

@cache
def K(r, a):
    if len(a) == 1:
        return int(r == a)
    if any(x < y for x, y in zip(accumulate(r), accumulate(a))):
        return 0
    return sum(K(t, a[:-1]) for t in predecessors(r, a[-1]))

pairs = Counter()
shapes = Counter()
minimizers = Counter()
best = {}
block_min = {}
hits = []

for n in range(3, 8):
    for p in range(1, n - 1):
        for q in range(1, n - p):
            s = n - p - q
            D = p*q + p*s + q*s - (n - 1)
            if not 3 <= D <= 5:
                continue
            for v in range(1, 21):
                for u in range(v + 1, (20 - q*v) // p + 1):
                    r = (u,)*p + (v,)*q + (0,)*s
                    mass = sum(r)
                    rp = tuple(accumulate(r[:-1]))
                    eligible = False
                    for a in contents(mass, n, u - 1):
                        if not all(x > y for x, y in zip(rp, accumulate(a[:-1]))):
                            continue
                        eligible = True
                        k = K(r, a)
                        assert k > 0
                        pairs[D] += 1
                        key = (D, p, q, s)
                        block_min[key] = min(k, block_min.get(key, k))
                        witness = (k, mass, r, a)
                        if D not in best or k < best[D][0]:
                            minimizers[D] = 0
                        if D not in best or k <= best[D][0]:
                            minimizers[D] += 1
                            best[D] = min(witness, best.get(D, witness))
                        if k == 3:
                            hits.append((D, r, a))
                    shapes[D] += int(eligible)

for D in sorted(best):
    k, mass, r, a = best[D]
    last_strip = [(t, K(t, a[:-1])) for t in predecessors(r, a[-1])
                  if K(t, a[:-1])]
    print("D", D, "eligible shapes", shapes[D], "pairs", pairs[D],
          "minimum", k, "pairs attaining minimum", minimizers[D])
    print("  witness rho, a:", r, a, "penultimate shapes and counts:", last_strip)
    print("  minima by (p,q,s):", {key[1:]: value for key, value in sorted(block_min.items())
                                    if key[0] == D})

print("Base-count-three pairs:", len(hits))
for D, r, a in hits:
    lam = tuple(sum(a[i+1:]) for i in range(len(a)))
    nu = tuple(x + y for x, y in zip(lam, a))
    counts = [K(tuple(m*x for x in r), tuple(m*x for x in a))
              for m in range(1, 2*D - 1)]
    first = next((m for m, k in enumerate(counts, 1)
                  if k not in (2*m + 1, comb(m + 2, 2))), None)
    print("D", D, "rho, a", r, a, "LR (lambda,mu,nu)", (lam, r, nu),
          "counts from M=1:", counts, "first M outside both:", first)
```
