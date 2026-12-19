```python
from bisect import bisect_right
from fractions import Fraction
from math import gcd, isqrt

L = 10**36
primes = (2, 3, 5, 7, 11, 13, 17, 23, 31, 109)

def factor_T(T):
    out = []
    for r in primes:
        e = 0
        while T % r == 0:
            T //= r
            e += 1
        if e:
            out.append((r, e))
    assert T == 1
    return out

def describe(rec):
    n, den, (s, T, p, q, k, d) = rec
    P = abs(d)*p*k*q
    mid = T*(2*q)**s
    return dict(R=str(Fraction(n, den)), factors=factor_T(T), s=s, T=T,
                p=p, q=q, k=k, d=d, P=P, margin=n-den,
                Legendre_slacks=(mid-(2*q*p-1)**s, (2*q*p+1)**s-mid))

def search(s):
    # Table lookup for the high bits, then integer Newton from an upper bound.
    table = [i**s for i in range(4097)]
    def root(T):
        if s == 4:
            return isqrt(isqrt(T))
        shift = max(0, (T.bit_length()-1)//s - 11)
        h = bisect_right(table, T >> (s*shift)) - 1
        if not shift:
            return h
        x = (h+1) << shift
        while True:
            y = ((s-1)*x + T//x**(s-1))//s
            if y >= x:
                return x
            x = y

    powers = []
    for r in primes:
        rows = []
        u, e = r, 1
        while u <= L:
            rows.append((u, r**(e//s), r**(e%s)))
            u *= r
            e += 1
        powers.append(rows)

    best = [(0, 1, None)]*4
    alt = (0, 1, None)
    counts = [0]*4
    nT = eligible = hits = alt_hits = controls = 0

    def visit(start, pref, qp, kp, rad, left):
        nonlocal nT, eligible, hits, alt_hits, controls, alt
        cap = L//pref
        for i in range(start, len(primes)):
            radical = rad*primes[i]
            for u, qu, ku in powers[i]:
                if u > cap:
                    break
                T, q, k = pref*u, qp*qu, kp*ku
                nT += 1
                if left > 1:
                    visit(i+1, T, q, k, radical, left-1)
                if q == 1 or k == 1:
                    continue
                eligible += 1
                a = root(T)
                low, high = a**s, (a+1)**s
                assert low < T < high
                for p, v in ((a, low), (a+1, high)):
                    if gcd(p, radical) != 1:
                        continue
                    d = v-T
                    P = abs(d)*p*k*q
                    den = P**3
                    n = min(v, T)**2
                    m = max(v, T)**2
                    b = 2*(k > 5000) + (abs(d) > 8)
                    counts[b] += 1
                    old = best[b]
                    if n*old[1] > old[0]*den:
                        best[b] = (n, den, (s, T, p, q, k, d))
                    if m*alt[1] > alt[0]*den:
                        alt = (m, den, (s, T, p, q, k, d))
                    if n > den:
                        hit = describe((n, den, (s, T, p, q, k, d)))
                        assert min(hit["Legendre_slacks"]) > 0
                        print("HIT", hit, flush=True)
                        hits += 1
                    alt_hits += (m > den)
                    if s == 5 and T == 109*3**10 and p == 23:
                        assert (q, k, d, P) == (9, 109, 2, 45126)
                        assert n*10609624 == den*4782969
                        controls += 1

    visit(0, 1, 1, 1, 1, 3)
    assert controls == int(s == 5)
    return nT, eligible, counts, best, alt, hits, alt_hits

def strongest(records):
    return max((r for r in records if r[2] is not None),
               key=lambda r: Fraction(r[0], r[1]))

runs = []
for s in range(4, 13):
    row = search(s)
    runs.append(row)
    nT, eligible, counts, best, alt, hits, alt_hits = row
    r = strongest(best)
    print("degree", s, "T", nT, "eligible_T", eligible, "tested", sum(counts),
          "max_R", str(Fraction(r[0], r[1])), "hits_min/max", (hits, alt_hits),
          flush=True)

assert len({r[0] for r in runs}) == 1
for label, bins in (("all", (0,1,2,3)), ("k>5000", (2,3)),
                    ("|d|>8", (1,3)), ("k>5000 AND |d|>8", (3,))):
    winner = strongest(r[3][b] for r in runs for b in bins)
    print(label, "tested", sum(r[2][b] for r in runs for b in bins),
          describe(winner))
print("larger-numerator global maximum", describe(strongest(r[4] for r in runs)))
```
