```python
from math import gcd
from fractions import Fraction

H = 1 << 143
assert 8192**11 == H < 8193**11
assert 3**90 <= H < 3**91

def better(x, y):
    return x is not None and (y is None or x[0] * y[1] > y[0] * x[1])

def describe(x):
    if x is None:
        return None
    num, den, s, p, q, k, d, M, P = x
    legendre = (2*p*q - 1)**s < k*(2*q*q)**s < (2*p*q + 1)**s
    return dict(s=s, p=p, q=q, k=k, d=d, M=M, P=P,
                R=str(Fraction(num, den)), legendre=legendre)

def scan(s):
    powers = []
    n = 0
    while (v := n**s) <= H:
        powers.append(v)
        n += 1
    perfect = set(powers)
    pmax = len(powers) - 1
    raw = (pmax - 1)*(pmax - 2)//2
    primitive = tested = high = wins = ties = 0
    best = [None, None]  # Split by k <= 5000 and k > 5000.
    for p in range(3, pmax + 1):
        A = powers[p]
        for q in range(2, p):
            if gcd(p, q) != 1:
                continue
            primitive += 1
            Q = powers[q]
            k, d = divmod(A, Q)
            if 2*d > Q:
                k += 1
                d -= Q
            T = A - d
            if k < 2 or T > H or gcd(p, k) != 1 or k in perfect:
                continue
            tested += 1
            j = k > 5000
            high += j
            M = min(A, T)
            P = abs(d)*p*k*q
            num, den = M*M, P**3
            if num >= den:
                if num == den:
                    ties += 1
                else:
                    wins += 1
                    L, Y, U = (2*p*q-1)**s, k*(2*q*q)**s, (2*p*q+1)**s
                    assert L < Y < U and T == k*Q
                    print("HIT", dict(s=s, p=p, q=q, k=k, d=d, M=M, P=P,
                                      excess=num-den, lower_gap=Y-L, upper_gap=U-Y),
                          flush=True)
            b = best[j]
            if b is None or num*b[1] > b[0]*den:
                best[j] = (num, den, s, p, q, k, d, M, P)
    return (raw, primitive, tested, high, wins, ties), best

overall = [0]*6
records = [None, None]
print("counts: raw (s,p,q), coprime (p,q), tested, tested k>5000, wins, ties")
for lo, hi in [(11,11), (12,12), (13,13), (14,19), (20,29), (30,59), (60,90)]:
    group = [0]*6
    top = None
    for s in range(lo, hi+1):
        counts, best = scan(s)
        group = [a+b for a,b in zip(group, counts)]
        for j, x in enumerate(best):
            if better(x, top):
                top = x
            if better(x, records[j]):
                records[j] = x
    overall = [a+b for a,b in zip(overall, group)]
    print("degrees", lo, hi, "counts", group, "best tested", describe(top), flush=True)
print("TOTAL", overall)
print("best tested k<=5000:", describe(records[0]))
print("best tested k>5000:", describe(records[1]))
```
