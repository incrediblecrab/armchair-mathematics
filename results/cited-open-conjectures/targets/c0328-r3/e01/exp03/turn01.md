```python
from collections import Counter

pairs = [(b, c, b*c//3) for b in range(5, 25) for c in range(b, 193)
         if b*c % 3 == 0]
K = max(min(d + 24, b*c//2) for b, c, d in pairs)

# H[r] is the reciprocal of (1-q^2)...(1-q^r), through degree K.
h = [1] + [0]*K
H = {}
for r in range(2, 25):
    for k in range(r, K + 1):
        h[k] += h[k-r]
    H[r] = h.copy()

def slopes(r, s, hi):
    p = H[r][:hi+1]
    for shift in range(s + 1, min(s + r, hi) + 1):
        for k in range(hi, shift - 1, -1):
            p[k] -= p[k-shift]
    return p

def pascal(r, s, hi):
    # G(i,j) = G(i-1,j) + q^i G(i,j-1); both boundary polynomials are 1.
    rows = [[1] + [0]*hi for _ in range(r+1)]
    for j in range(1, s+1):
        for i in range(1, r+1):
            low, old = rows[i-1], rows[i]
            rows[i] = low[:i] + [x+y for x, y in zip(low[i:], old)]
    return rows[r]

counts, best = {}, {}
negative_count = 0
last_tie = None
for b, c, d in pairs:
    lo, hi = max(1, d-24), min(d+24, b*c//2)
    L, R = slopes(b, c, hi), slopes(3, d, hi)
    negatives = []
    for k in range(lo, hi+1):
        gap = L[k] - R[k]
        record = (gap, abs(k-d), b, c, d, k, L[k], R[k])
        groups = ["all"]
        if k == d:
            groups.append("k=d")
        if b == 6:
            groups.append("b=6")
        if c >= 30:
            groups.append("c>=30")
        if R[k] > 0:
            groups.append("subtracted slope positive")
        for group in groups:
            counts.setdefault(group, Counter())[(gap > 0) - (gap < 0)] += 1
            if group not in best or record < best[group]:
                best[group] = record
        if gap == 0 and R[k] > 0:
            tie = (c, b, d, k, R[k])
            if last_tie is None or tie > last_tie:
                last_tie = tie
        if gap < 0:
            negatives.append(k)
    if negatives:
        A, B = pascal(b, c, hi), pascal(3, d, hi)
        for k in negatives:
            before, after = A[k-1]-B[k-1], A[k]-B[k]
            assert before > after and after-before == L[k]-R[k]
            negative_count += 1
            if negative_count <= 10:
                print("Verified (3,b,c,d;k), adjacent D coefficients:",
                      (3,b,c,d,k), before, after)
    if b == 6 and c in (6, 12, 24, 48, 96, 192):
        print("At (3,b,c,d;k), slopes and gap:",
              (3,b,c,d,d), L[d], R[d], L[d]-R[d])

print("Parameter pairs:", len(pairs), "verified descents:", negative_count)
print("Group: (negative, zero, positive); minimum (gap, |k-d|, b,c,d,k, left,right)")
for group, tally in counts.items():
    print(group, tuple(tally[i] for i in (-1, 0, 1)), best[group])
print("Largest c with a positive-slope tie (c,b,d,k,slope):", last_tie)

_, _, b, c, d, k, left, right = best["subtracted slope positive"]
A, B = pascal(b, c, k), pascal(3, d, k)
assert (A[k]-A[k-1], B[k]-B[k-1]) == (left, right)
print("Closest-to-d minimizer with positive subtracted slope:",
      (3,b,c,d,k), "adjacent G coefficients:", (A[k-1], A[k]), (B[k-1], B[k]),
      "adjacent D coefficients:", (A[k-1]-B[k-1], A[k]-B[k]))
```
