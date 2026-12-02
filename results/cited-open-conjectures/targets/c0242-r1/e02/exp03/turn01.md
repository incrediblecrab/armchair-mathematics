```python
from collections import Counter
from math import isqrt

def prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x) + 1))

# p(n) <= n-3 iff [n-2, n+1] contains no prime.
sizes = [n for n in range(8193, 8452, 2)
         if not any(prime(x) for x in range(n - 2, n + 2))]
masks = {}
for p in (4, 6):
    masks[p] = []
    for m in range(1, (1 << p) - 1):
        a = tuple((m >> r) & 1 for r in range(p))
        if sum(a[::2]) == sum(a[1::2]):
            masks[p].append((m, a))
assert [len(masks[p]) for p in (4, 6)] == [4, 18]

def decode(target, weights, prefix):
    digits = [0] * len(prefix)
    for k in reversed(range(len(prefix))):
        h = prefix[k]  # maximum absolute contribution from indices < k
        d = 1 if target > h else -1 if target < -h else 0
        target -= d * weights[k]
        if not -h <= target <= h:
            return None, k
        digits[k] = -d if k & 1 else d
    assert target == 0
    return digits, None

def direct_moments(F):
    n = len(F) - 1
    signed_binom = 1
    M = [0, 0, 0, 0]
    for k, bit in enumerate(F):
        if bit:
            t = signed_binom
            for j in range(4):
                M[j] += t
                t *= n - 2*k
        if k < n:
            signed_binom = -signed_binom * (n - k) // (k + 1)
    return tuple(M)

stats = {p: Counter() for p in masks}
failure_indices = {(p, j): [] for p in masks for j in (0, 1)}
cutoffs, changed_records, hits = [], [], []

for n in sizes:
    B = [1]
    for k in range(n // 2):
        B.append(B[-1] * (n-k) // (k+1))
    W = [(n-2*k)*b for k, b in enumerate(B)]
    PB, PW = [], []
    sb = sw = 0
    for b, w in zip(B, W):
        if b <= 2*sb or w <= 2*sw:
            break
        PB.append(sb)
        PW.append(sw)
        sb += b
        sw += w
    K = len(PB) - 1
    cutoffs.append(K)

    for p in masks:
        c = stats[p]
        coreB, coreW = [0]*p, [0]*p
        for k in range(K+1, len(B)):
            s = -1 if k & 1 else 1
            coreB[k % p] += s*B[k]
            coreW[k % p] += s*W[k]

        for m, a in masks[p]:
            c["cores"] += 1
            v0 = [a[r] - a[(n-r) % p] for r in range(p)]
            u0 = [a[r] + a[(n-r) % p] - 1 for r in range(p)]
            t0 = -sum(b*v for b, v in zip(coreB, v0))
            t1 = -sum(w*u for w, u in zip(coreW, u0))

            # Positive control: targeting the template's actual full moments
            # instead of zero must recover every original tail digit.
            if n == sizes[0] and m == masks[p][0][0]:
                M = direct_moments([a[k % p] for k in range(n+1)])
                assert decode(t0+M[0], B, PB)[0] == [v0[k % p] for k in range(K+1)]
                assert decode(t1+M[1], W, PW)[0] == [u0[k % p] for k in range(K+1)]

            v, k0 = decode(t0, B, PB)
            u, k1 = decode(t1, W, PW)
            for j, kfail in enumerate((k0, k1)):
                if kfail is None:
                    c[f"M{j}_decodes"] += 1
                else:
                    failure_indices[p, j].append(kfail)
            if v is None or u is None:
                continue
            c["both_decode"] += 1
            if any(abs(x) + abs(y) != 1 for x, y in zip(v, u)):
                continue
            c["compatible"] += 1
            F = [a[k % p] for k in range(n+1)]
            for k, (x, y) in enumerate(zip(v, u)):
                F[k] = (1+y+x)//2
                F[n-k] = (1+y-x)//2
            assert set(F) == {0, 1}
            flips = tuple(k for k, b in enumerate(F) if b != a[k % p])
            M = direct_moments(F)
            assert M[:2] == (0, 0)
            c["changed"] += bool(flips)
            c["M2_zero"] += M[2] == 0
            c["M3_zero"] += M[3] == 0
            if flips:
                changed_records.append((n, p, m, flips, M))
            if M == (0, 0, 0, 0):
                c["hits"] += 1
                hits.append((n, p, m, flips, M))

print("eligible sizes:", len(sizes), "first/last:", (sizes[0], sizes[-1]),
      "K min/max:", (min(cutoffs), max(cutoffs)))
cols = ("cores", "M0_decodes", "M1_decodes", "both_decode", "compatible",
        "changed", "M2_zero", "M3_zero", "hits")
print("period", *cols)
for p, c in stats.items():
    print(p, *(c[col] for col in cols))
    for j in (0, 1):
        ks = failure_indices[p, j]
        if ks:
            print("  M%d interval failures: %d; rejecting k min/max: %s"
                  % (j, len(ks), (min(ks), max(ks))))
print("changed completions:", len(changed_records))
for record in changed_records[:3]:
    print("changed (n, period, mask, flipped weights, centered moments):", record)
print("four-zero certificates (mask bit r is the template at residue r):", hits)
```
