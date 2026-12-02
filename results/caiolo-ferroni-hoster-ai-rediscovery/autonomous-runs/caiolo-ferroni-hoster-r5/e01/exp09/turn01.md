```python
from math import comb
from time import monotonic
import sympy as sp

t = sp.Symbol("t")

def dowling(R, m):
    c = [1]
    T = [[1]]
    for r in range(1, R + 1):
        a = 1 + (r - 1) * m
        c = [a*v + w for v, w in zip(c + [0], [0] + c)]
        delta = [0] * (r + 1)
        for k in range(r - 1):
            for i, v in enumerate(T[k]):
                w = c[k] * v
                delta[i + 1] += w
                delta[i + r - k] -= w
        row, s = [], 0
        for v in delta[:r]:
            s += v
            row.append(s)
        T.append(row)
        H = row.copy()
        for k in range(r):
            for i, v in enumerate(T[k]):
                H[i] += c[k] * v
        assert H == H[::-1] and H[0] == c[0]
        rem, G = H.copy(), []
        for i in range((r - 1)//2 + 1):
            v = rem[i]
            G.append(v)
            n = r - 1 - 2*i
            for j in range(n + 1):
                rem[i + j] -= comb(n, j) * v
        assert not any(rem)
        yield r, H, G

start = monotonic()
orders = [1, *range(3, 33), 64, 256, 1000, 10**6, 10**12]
tested = 0
for m in orders:
    for r, H, G in dowling(40, m):
        if (r, m) == (7, 1):
            assert G == [5040, 147518, 416724, 85680]
        if r < (8 if m == 1 else 6):
            continue
        P = sp.Poly.from_list(G[::-1], gens=t, domain=sp.ZZ)
        # Exact rational isolating intervals with multiplicities, not approximate roots.
        intervals = P.intervals(sup=0)
        tested += 1
        if sum(mult for _, mult in intervals) != P.degree():
            print("CANDIDATE r,m =", r, m, "H ascending =", H, "G ascending =", G)
            print("square-free factors =", P.sqf_list())
            print("all real isolating intervals =", P.intervals(), flush=True)
            raise SystemExit
        if (r, m) in {(8, 1), (6, 3), (9, 3)}:
            print("r,m =", r, m, "G ascending =", G, "isolators =", intervals, flush=True)
    if m in (1, 3, 16, 32, 10**12):
        print("through m =", m, "certified pairs =", tested,
              "seconds =", round(monotonic() - start, 2), flush=True)
print("PASS: orders =", orders, "max rank = 40, certified pairs =", tested)
```
