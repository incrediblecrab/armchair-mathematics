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
    if not 0 <= j <= n:
        return zero
    if j in (0, n):
        return one
    return gaussian(n-1, j-1) + T**j * gaussian(n-1, j)

@cache
def tfact(n):
    return one if n == 0 else tfact(n-1) * gaussian(n, 1)

def weights(n, b):
    # (7.2) via its polynomial form (7.4)-(7.5).
    g = [(-1)**(b-j) * T**comb(b-j+1, 2) * gaussian(n-b-j, b-j)
         for j in range(b+1)] + [zero]
    f = [g[j]-g[j+1] for j in range(b+1)]
    for i in range(b+1):
        assert sum((f[j]*gaussian(n-2*i, j-i) for j in range(i, b+1)),
                   zero) == (one if i == b else zero)
    return f

def fillings(h):
    cells = [(r, c) for r in range(h) for c in range(h-r)]  # bottom row r=0
    n = len(cells)
    idx = {cell: u for u, cell in enumerate(cells)}
    triples, vertical = [], []
    for u, (r, c) in enumerate(cells):
        south = idx[r-1, c] if r else n
        triples.extend((u, south, idx[r, d]) for d in range(c+1, h-r))
        if r:
            vertical.append((u, south, h-r-c))
    hist = []
    a = [1]*n + [3]  # 3 represents infinity below row 0
    for j in range(5):
        counts = Counter()
        for subset in combinations(range(n), j):
            for u in subset:
                a[u] = 2
            maj = sum(w for u, v, w in vertical if a[u] > a[v])
            inv = sum(((a[u] > a[v]) + (a[w] <= a[v]) + (a[u] <= a[w])) == 1
                      for u, v, w in triples)
            counts[inv, maj] += 1
            for u in subset:
                a[u] = 1
        assert sum(counts.values()) == comb(n, j)
        assert counts == Counter({(m, i): v for (i, m), v in counts.items()})
        hist.append(counts)
    assert hist[0] == {(0, 0): 1}
    assert hist[1] == Counter((c, r) for r, c in cells)
    return hist, len(triples)

def terms(p):
    return {int(d): int(v) for (d,), v in p.as_dict().items()}

tested = column_checks = neg_cases = neg_degrees = pos_degrees = gaps_total = 0
reduced_neg_cases = reduced_neg_degrees = zero_cases = 0
print("h k b | support endpoints | endpoint coefficients | gaps | min nonzero | negatives(reduced,final)")
for h in range(5, 9):
    n = comb(h+1, 2)
    hist, N = fillings(h)
    assert N == comb(h+1, 3)  # n(lambda')
    fs = {b: weights(n, b) for b in (0, 2, 3, 4)}
    for k in (2, 3, 7):
        Hshift = []
        for counts in hist:
            coeff = Counter()
            for (inv, maj), mult in counts.items():
                coeff[k*(N-inv)+maj] += mult
            Hshift.append(Poly.from_dict({(d,): v for d, v in coeff.items()}, x, domain=ZZ))
        for b, f in fs.items():
            raw = sum((fj*Hj for fj, Hj in zip(f, Hshift)), zero)
            reduced = raw.exquo((one-T)**b)
            factor = tfact(b)*tfact(n-2*b)
            final = reduced*factor
            if b == 0:
                assert final == T**(k*N)*tfact(n)
                column_checks += 1
                continue
            tested += 1
            a = terms(final)
            rneg = sum(v < 0 for v in terms(reduced).values())
            reduced_neg_cases += (rneg > 0)
            reduced_neg_degrees += rneg
            neg = sorted(d for d, v in a.items() if v < 0)
            neg_degrees += len(neg)
            pos_degrees += sum(v > 0 for v in a.values())
            if not a:
                zero_cases += 1
                print(h, k, b, "| zero polynomial")
                continue
            lo, hi = min(a), max(a)
            gaps = hi-lo+1-len(a)
            gaps_total += gaps
            print(h, k, b, "|", lo, hi, "|", a[lo], a[hi], "|", gaps, "|",
                  min(a.values()), "|", rneg, len(neg))
            if neg:
                neg_cases += 1
                if neg_cases == 1:
                    d = neg[0]
                    print("CERTIFICATE h,k,b,n,degree,value:", h, k, b, n, d, a[d])
                    parts = []
                    for j in range(b+1):
                        print("j =", j, "f_j =", sorted(terms(f[j]).items()),
                              "H_j =", sorted((e-k*N, v) for e, v in terms(Hshift[j]).items()))
                        parts.append(sum(v*comb(d-e+b-1, b-1)
                                         for e, v in terms(factor*f[j]*Hshift[j]).items() if e <= d))
                    assert sum(parts) == a[d]
                    print("signed contributions in j order:", parts)
            if (h, k, b) == (8, 7, 4):
                print("Largest case, first and last five coefficients:",
                      [a.get(i, 0) for i in range(lo, lo+5)],
                      [a.get(i, 0) for i in range(hi-4, hi+1)])
print("cases, column checks, zero cases, negative cases, negative degrees, positive degrees, interior zeros:",
      tested, column_checks, zero_cases, neg_cases, neg_degrees, pos_degrees, gaps_total)
print("before factorial multiplication, negative cases and negative degrees:",
      reduced_neg_cases, reduced_neg_degrees)
```
