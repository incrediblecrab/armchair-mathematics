```python
from fractions import Fraction as F
from math import comb

def normalized_rows(d, n, t, lo, hi):
    # Coordinates are in the monomial basis, ordered by increasing k.
    mult = [comb(n, k) * comb(n - k, d - 2*k) for k in range(lo, hi + 1)]
    rows = []
    for i in range(lo, hi + 1):
        row = [F(0)] * len(mult)
        row[i - lo] = F(1)
        for k in range(i - 1, lo - 1, -1):
            row[k-lo] = (row[k+1-lo] * t * (d-2*k) * (d-2*k-1)
                         / ((i-k) * (1 + t*(d-i-k))))
        h = sum(a*b for a, b in zip(row, mult))
        rows.append([a/h for a in row])
    return rows

for sigma, tau in [(F(1,4), F(1,2)), (F(1), F(3,2)), (F(4), F(16))]:
    covers = positive = zero = negative = 0
    smallest = largest = witness = None
    for d in range(6, 25):
        for n in ((3*d + 3)//4, d, 2*d):
            lo, hi = max(0, d-n), d//2
            S = normalized_rows(d, n, sigma, lo, hi)
            T = normalized_rows(d, n, tau, lo, hi)
            for i in range(lo + 1, hi + 1):
                u = i-lo
                target = [a-b for a, b in zip(T[u], T[u-1])]
                residual = target[:]
                c = [F(0)] * (u+1)
                for j in range(u, -1, -1):
                    c[j] = residual[j] / S[j][j]
                    for h in range(j+1):
                        residual[h] -= c[j]*S[j][h]
                assert not any(residual) and sum(c) == 0
                tails = [sum(c[j:]) for j in range(1, u+1)]
                for h, a in enumerate(target):
                    assert a == sum(tails[j-1]*(S[j][h]-S[j-1][h])
                                    for j in range(1, u+1))
                covers += 1
                for k, v in enumerate(tails, lo+1):
                    positive += v > 0
                    zero += v == 0
                    negative += v < 0
                    item = (v, d, n, i, k)
                    if smallest is None or v < smallest[0]:
                        smallest = item
                    if largest is None or v > largest[0]:
                        largest = item
                    if v < 0 and witness is None:
                        witness = (d, n, i, k, str(v), [str(x) for x in c])
                if (d, n, i) == (6, 6, 3):
                    print(f"sample sigma={sigma} tau={tau} d=n=6 i=3:",
                          [str(x) for x in tails], "(k=1,2,3)")
    print(f"sigma={sigma} tau={tau}: covers={covers}, "
          f"positive={positive}, zero={zero}, negative={negative}")
    for label, (v, d, n, i, k) in [('min', smallest), ('max', largest)]:
        print(f"  {label}={v} at d={d} n={n} i={i} k={k}")
    if witness is not None:
        print("  negative certificate (d,n,i,k,tail,c in ascending order):", witness)
```
