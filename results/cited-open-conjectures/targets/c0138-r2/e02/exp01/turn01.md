```python
from fractions import Fraction
from itertools import product
from math import gcd, prod
from pathlib import Path
from sympy import divisors, isprime

# Each line is a row of the supplied paper, with superscripts flattened as in
# the transcription. Recover the factorizations using the exact sum identity.
tables = {
    1: """
2 | 310 109 | 235
112 | 32 56 73 | 221 23
19 1307 | 7 292 318 | 28 322 54
283 | 511 132 | 28 38 173
1 | 2 37 | 54 7
13 196 | 230 5 | 313 112 31
""",
    3: """
214 118 293 1123 36312 | 38 174 432 1637 | 728 9491
237 312 91093 | 513 1315 2939 | 723 11 793345871
27 54 722 | 194 37 474 536 | 314 11 139 191 7829
513 712 118 13 | 213 330 113 2297 712573 | 173 1911 433 534
56 25710 | 33 7 116 31 415 1132 8342669 | 277 173 199
176 23 594 449 | 316 510 972 | 231 14813
216 53 79 115 23 479 997 | 317 175 192 616 | 13 10311 1492
134 17 2272 2573 | 212 320 313 | 519 292 53
235 435 397 | 333 53 | 227 7 29 733 101
59 72 118 | 25 199 2819 | 3 132 315 434
"""
}

def terms(text):
    if text.strip() == "1":
        return {1: {}}
    choices = []
    for t in text.split():
        opts = [(int(t), 1)] if isprime(int(t)) else []
        for i in range(1, len(t)):
            prime, suffix = int(t[:i]), t[i:]
            if isprime(prime) and suffix[0] != "0" and 2 <= int(suffix) <= 150:
                opts.append((prime, int(suffix)))
        choices.append(opts)
    out = {}
    for factors in product(*choices):
        if any(x[0] >= y[0] for x, y in zip(factors, factors[1:])):
            continue
        out[prod(l**e for l, e in factors)] = dict(factors)
    return out

eligible = []
controls = []
for table, text in tables.items():
    decoded = quality = filtered = perfect = tested = hits = 0
    for row, line in enumerate(text.strip().splitlines(), 1):
        A, B, C = map(terms, line.split("|"))
        matches = [(a, b, a+b) for a in A for b in B
                   if a < b and gcd(a, b) == 1 and a+b in C]
        if len(matches) != 1:
            print("DECODE ISSUE", table, row, matches)
            continue
        a, b, c = matches[0]
        decoded += 1
        N = prod(A[a]) * prod(B[b]) * prod(C[c])
        quality += c*c > N**3
        if b*b <= N**3:
            continue
        filtered += 1
        for T, Ft, U, Fu in [(b, B[b], c, C[c]), (c, C[c], b, B[b])]:
            for s in map(int, divisors(gcd(*Ft.values()))):
                if s < 4:
                    continue
                perfect += 1
                p = prod(l**(e//s) for l, e in Ft.items())
                q = prod(l**(e//s) for l, e in Fu.items())
                k = U // q**s
                if q == 1 or k == 1:
                    continue
                P = a*p*k*q
                assert p**s == T and U == k*q**s
                assert gcd(p, k*q) == 1 and P % N == 0
                ratio = Fraction(b*b, P**3)
                tested += 1
                eligible.append((ratio, table, row, s, p, q, k, a, P))
                if (a, T, s) == (2, 23**5, 5):
                    controls.append((N, b*b, N**3, P, P**3, ratio))
                if b*b > P**3:
                    # Legendre certificate: |p/q - k^(1/s)| < 1/(2q^2).
                    L, H, K = (2*p*q-1)**s, (2*p*q+1)**s, k*(2*q*q)**s
                    assert L < K < H
                    assert any(e % s for e in Fu.values())
                    print("HIT", (a,b,c), (s,p,q,k), N, P, b*b-P**3, (L,K,H))
                    hits += 1
    print("table, decoded, quality>3/2, b-filter, power orientations/degrees, eligible, hits:",
          table, decoded, quality, filtered, perfect, tested, hits)

assert len(controls) == 1 and controls[0][-1] == Fraction(4782969, 10609624)
print("control N,b²,N³,P,P³,b²/P³:", controls[0])
print("eligible in decreasing b²/P³:", sorted(eligible, reverse=True))
print("possible additional catalogues in working directory:",
      sorted(p.name for p in Path(".").iterdir()
             if not p.name.startswith(".") and
             (any(w in p.name.lower() for w in ("abc","triple","smit","catalog","table","data"))
              or p.suffix.lower() in {".csv",".tsv",".dat",".gz",".bz2",".xz",".zip"}))[:100])
```
