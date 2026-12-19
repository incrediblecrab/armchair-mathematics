```python
from collections import Counter
from math import gcd, isqrt

N = 57
span = N - 1
anchors = Counter()
windows = Counter()
best = 0
best_example = None
first_win = None

for h in range(1, isqrt(span) + 1):
    for k in range(-57, 58):
        if k in (0, h) or gcd(h, k) != 1:
            continue
        num = h * k * (k - h)
        for P in range(1, span + 1):
            for R in range(P - span, span + 1):
                if R in (0, P):
                    continue
                den = h * R - k * P
                if num * den <= 0 or abs(num) > abs(den):
                    continue
                g = gcd(num, den)
                L, M = abs(num) // g, abs(den) // g
                # lambda=L/M; multiply all signed roots by 2*h*M/D'.
                X = L * P - h*h*M
                if X <= 0:
                    continue
                d = 2*h*M
                A, q = X*X, 4*h*h*M*L
                assert A + P*q == (X + h*d)**2
                assert A + R*q == (X + k*d)**2
                anchors[h] += 1

                lo, hi = min(0, R), max(P, R)
                start = hi - span
                hits = []
                prefix = [0]
                for n in range(start, lo + span + 1):
                    v = A + n*q
                    hit = v >= 0 and isqrt(v)**2 == v
                    hits.append(hit)
                    prefix.append(prefix[-1] + hit)
                for j in range(lo - start + 1):
                    count = prefix[j + N] - prefix[j]
                    windows[count] += 1
                    if count > best or (count >= 13 and first_win is None):
                        a = A + (start + j)*q
                        indices = [i for i in range(N) if hits[j+i]]
                        example = dict(N=N, q=q, a=a, indices=indices,
                                       roots=[isqrt(a+i*q) for i in indices],
                                       h=h, k=k, P=P, R=R, lam=(L,M))
                        if count > best:
                            best, best_example = count, example
                        if count >= 13 and first_win is None:
                            first_win = example

benchmark = [i for i in range(N) if isqrt(1 + 24*i)**2 == 1 + 24*i]
print("benchmark indices:", benchmark)
print("anchor tuples by h:", sorted(anchors.items()), "total:", sum(anchors.values()))
print("57-term windows by hit count (anchor multiplicity):", sorted(windows.items()))
print("total windows:", sum(windows.values()), "maximum:", best)
print("maximizer:", best_example)
print("first strict win:", first_win)
```
