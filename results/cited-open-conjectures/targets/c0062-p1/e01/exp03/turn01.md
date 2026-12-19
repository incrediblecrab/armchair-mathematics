```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
from sympy import Poly, ZZ, symbols

x = symbols("t")
T = Poly(x, x, domain=ZZ)
one = T**0
zero = one - one

@cache
def gaussian(n, j):
    if j < 0 or j > n:
        return zero
    if j == 0 or j == n:
        return one
    return gaussian(n-1, j-1) + T**j * gaussian(n-1, j)

@cache
def tfact(n):
    return one if n == 0 else tfact(n-1) * gaussian(n, 1)

def elementary_weights(n, b):
    # Equations (7.4)-(7.5), a division-free form of (7.2).
    L = [(-1)**(b-j) * T**comb(b-j+1, 2) * gaussian(n-b-j, b-j)
         for j in range(b+1)] + [zero]
    f = [L[j] - L[j+1] for j in range(b+1)]
    for i in range(b+1):
        assert sum((f[j] * gaussian(n-2*i, j-i) for j in range(i, b+1)),
                   zero) == (one if i == b else zero)
    return f

def filling_histograms(h):
    # French diagram: r=0 is the bottom row; c=0 is the leftmost column.
    cells = [(r, c) for r in range(h) for c in range(h-r)]
    n = len(cells)
    idx = {cell: u for u, cell in enumerate(cells)}
    triples, vertical = [], []
    for u, (r, c) in enumerate(cells):
        south = idx[r-1, c] if r else n
        triples.extend((u, south, idx[r, d]) for d in range(c+1, h-r))
        if r:
            vertical.append((u, south, h-r-c))  # leg(u)+1
    hist = []
    for j in range(5):
        counts = Counter()
        filling = [1]*n + [3]  # 3 represents infinity below the diagram
        for twos in combinations(range(n), j):
            for u in twos:
                filling[u] = 2
            maj = sum(w for a, b, w in vertical if filling[a] > filling[b])
            inv = sum((int(filling[a] > filling[b]) + (filling[c] <= filling[b])
                       + (filling[a] <= filling[c])) == 1 for a, b, c in triples)
            counts[inv, maj] += 1
            for u in twos:
                filling[u] = 1
        assert sum(counts.values()) == comb(n, j)
        assert counts == Counter({(m, i): v for (i, m), v in counts.items()})
        hist.append(counts)
    assert hist[0] == {(0, 0): 1}
    assert hist[1] == Counter((c, r) for r, c in cells)
    return hist, len(triples)

tested = negative_cases = total_negative = positive_degrees = interior_zeros = 0
print("h k b | first last | endpoint coefficients | internal zeros | min nonzero | negatives (reduced,final)")
for h in range(5, 9):
    n = comb(h+1, 2)
    hist, N = filling_histograms(h)
    assert N == comb(h+1, 3)  # n(lambda')
    weights = {b: elementary_weights(n, b) for b in (0, 2, 3, 4)}
    for k in (2, 3, 7):
        Hshift = []
        for counts in hist:
            coeff = Counter()
            for (inv, maj), multiplicity in counts.items():
                coeff[k*(N-inv) + maj] += multiplicity
            Hshift.append(Poly.from_dict({(d,): v for d, v in coeff.items()}, x, domain=ZZ))
        for b, f in weights.items():
            numerator = sum((fj*Hj for fj, Hj in zip(f, Hshift)), zero)
            reduced = numerator.exquo((one-T)**b)
            final = reduced * tfact(b) * tfact(n-2*b)
            if b == 0:
                assert final == T**(k*N) * tfact(n)
                continue
            tested += 1
            a = {d: int(v) for (d,), v in final.as_dict().items()}
            neg = sorted(d for d, v in a.items() if v < 0)
            positive_degrees += sum(v > 0 for v in a.values())
            total_negative += len(neg)
            if not a:
                print(h, k, b, "| zero polynomial")
                continue
            lo, hi = min(a), max(a)
            gaps = hi-lo+1-len(a)
            interior_zeros += gaps
            print(h, k, b, "|", lo, hi, "|", a[lo], a[hi], "|", gaps, "|",
                  min(a.values()), "|", sum(v < 0 for v in reduced.as_dict().values()), len(neg))
            if neg:
                negative_cases += 1
                if negative_cases == 1:
                    d = neg[0]
                    print("CERTIFICATE h,k,b,n,degree,value:", h, k, b, n, d, a[d])
                    for j in range(b+1):
                        print("j =", j, "f_j =", sorted((e, int(v)) for (e,), v in f[j].as_dict().items()),
                              "H_j =", sorted((e-k*N, int(v)) for (e,), v in Hshift[j].as_dict().items()))
            if (h, k, b) == (8, 7, 4):
                print("Largest case, first and last five coefficients:",
                      [a.get(i, 0) for i in range(lo, lo+5)],
                      [a.get(i, 0) for i in range(hi-4, hi+1)])
print("cases, cases with negatives, negative degrees, positive degrees, interior zeros:",
      tested, negative_cases, total_negative, positive_degrees, interior_zeros)
```
