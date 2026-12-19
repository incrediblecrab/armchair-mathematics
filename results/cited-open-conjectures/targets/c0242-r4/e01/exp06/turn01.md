```python
from itertools import combinations
from math import comb, isqrt
from time import monotonic

def binomial_row(N):
    b = [1]
    for k in range(N):
        b.append(b[-1] * (N - k) // (k + 1))
    return b

def moments(n, m, E, O):
    h = n // 2
    selected = {s * r % m for r in E + O for s in (-1, 1)}
    assert len(selected) == 12 and 0 not in selected
    M = [0] * 4
    for k, b in enumerate(binomial_row(n)):
        if (k - h) % m in selected:
            v = (-1 if k % 2 else 1) * b
            for i in range(4):
                M[i] += v
                v *= k
    return M

def search():
    start = monotonic()
    cases = pairs = high_hits = low_hits = 0
    for t in range(273, 321):
        n = 30*t + 4
        h = n // 2
        j = h - 1
        b = binomial_row(2*j)
        first = 2 * ((isqrt(n - 1) + 2) // 2)
        for m in range(first, first + 32, 2):
            assert (m - 2)**2 < n <= first**2 if m == first else m*m >= n
            assert m <= h
            folded = [sum(b[i::m]) for i in range(m)]
            L = [folded[(r + j) % m] for r in range(m)]
            H = [L[r-1] + 2*L[r] + L[(r+1) % m] for r in range(m)]
            assert H[1:] == H[:0:-1] and L[1:] == L[:0:-1]
            assert sum(L) == 1 << (n-2) and sum(H) == 1 << n

            even = range(2, m//2, 2)
            odd = range(1, m//2, 2)
            by_high, by_low = {}, {}
            for E in combinations(even, 3):
                a, c, d = E
                x, y = H[a]+H[c]+H[d], L[a]+L[c]+L[d]
                by_high.setdefault(x, []).append(E)
                by_low[y] = by_low.get(y, 0) + 1
            for O in combinations(odd, 3):
                a, c, d = O
                x, y = H[a]+H[c]+H[d], L[a]+L[c]+L[d]
                low_hits += by_low.get(y, 0)
                for E in by_high.get(x, ()):
                    high_hits += 1
                    if sum(L[r] for r in E) == y:
                        M = moments(n, m, E, O)
                        print("MATCH", dict(t=t, n=n, m=m, even=E, odd=O,
                                            moments=M), flush=True)
                        assert M == [0, 0, 0, 0]
                        return
            cases += 1
            pairs += comb(len(even), 3) * comb(len(odd), 3)
        if (t-272) % 8 == 0 or monotonic()-start > 240:
            print("through t =", t, "period cases =", cases,
                  "triple pairs =", pairs, "C_h matches =", high_hits,
                  "C_(h-1) matches =", low_hits, "joint matches = 0",
                  "seconds =", round(monotonic()-start, 1), flush=True)
        if monotonic()-start > 240:
            return

search()
```
