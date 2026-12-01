```python
from fractions import Fraction
from itertools import count
import sympy as sp

q = sp.Symbol("q")
# Descending coefficients, omitting trailing zeros; degrees are before normalization.
rows = [
    ("125/full", (25,25,24,23), [
        "1 1 1 1 2 3 1 0 0 0 -1 -1",
        "2 8 17 31 48 72 95 106 100 96 82 48 32 18 -3 -14 -10 -15 -11 -3",
        "5 19 41 84 145 225 321 423 488 518 525 467 381 289 183 71 -3 -48 -64 -51 -28 -5",
        "1 4 10 21 34 55 81 112 140 161 170 167 155 129 97 64 31 1 -13 -16 -14 -5"]),
    ("125/open", (25,25,24,23), [
        "1 1 1 1 2 1",
        "2 8 17 30 42 58 75 80 82 78 69 52 42 29 17 10 6 2",
        "5 19 41 81 133 197 272 340 394 429 440 412 362 297 223 153 95 55 26 9 3",
        "1 4 10 20 32 49 70 94 116 134 145 147 140 124 102 78 54 34 19 8 3 1"]),
    ("125/delete-C", (25,25,24,23), [
        "1 1 1 1 1 -3 -7 -7 -4 0 6 14 12 6 -2 -9 -13 -9 -1 3 5 5 3 -2 -2",
        "2 8 17 29 39 47 44 14 -37 -73 -88 -98 -47 15 60 78 76 37 -11 -29 -30 -23 -15 11 11",
        "5 19 41 81 133 189 238 268 237 155 70 -50 -137 -170 -147 -97 -30 36 57 47 27 18 -15 -15",
        "1 4 10 21 34 54 77 100 116 119 111 90 67 39 14 -3 -14 -19 -15 -8 -4 3 3"]),
    ("224/full", (23,23,23,22), [
        "1 2 3 3 3 1 -1 -3 -2 -1 0 1",
        "4 17 36 60 90 114 131 141 120 67 25 0 -18 -24 -19 -28 -20 -2 3 2",
        "1 11 47 110 191 292 400 496 589 643 593 458 315 178 52 -31 -104 -131 -96 -37 4 5",
        "1 3 11 26 50 80 108 135 163 185 193 176 145 107 70 33 -8 -30 -35 -24 -5 1"]),
    ("224/open", (23,23,23,22), [
        "1 1 1 2 2",
        "4 13 23 35 53 71 84 90 84 72 59 41 33 20 8 5 4",
        "1 11 36 71 122 189 259 328 396 445 462 436 369 300 227 154 94 51 24 9 2",
        "1 3 8 17 32 52 76 98 114 126 142 154 150 132 102 70 48 32 18 8 2"]),
    ("224/delete-C", (23,23,23,22), [
        "1 2 3 3 1 -4 -10 -15 -10 1 14 22 15 4 -10 -13 -9 -3 3 3 2",
        "4 17 36 60 81 79 57 18 -54 -139 -168 -120 -39 45 106 88 54 13 -16 -28 -28 2 5",
        "1 11 47 110 189 271 332 354 340 285 160 -3 -109 -174 -204 -162 -114 -25 40 65 59 -3 -13 -1",
        "1 3 11 26 49 77 101 120 136 141 132 110 85 64 40 18 -13 -32 -29 -18 -2 3 1"])
]
expected = [
    (74350592,750888640,1064742584,128178844),
    (68157440,698437120,996612176,120348796),
    (56363580,609178330,941415430,123993810),
    (27643904,351904768,567445028,76306366),
    (17825792,241000192,400496480,55241320),
    (23315040,309232050,521830785,73419615)
]
minima = []
for (name, deg, text), chk in zip(rows, expected):
    def decode(s, n):
        cs = list(map(int,s.split()))
        return sp.Poly.from_list(cs+[0]*(n+1-len(cs)), q, domain=sp.ZZ)
    # First row's constant gamma has leading coefficients 1,1,1,2,3,1.
    if name == "125/full":
        text[0] = "1 1 1 2 3 1 0 0 0 -1 -1"
    a,b,c,d = [decode(s,n) for s,n in zip(text,deg)]
    assert tuple(p.eval(2) for p in (a,b,c,d)) == chk
    den = (b*c)**2
    num = den-4*a*c**3-4*d*b**3-27*(a*d)**2+18*a*b*c*d
    common = num.gcd(den)
    num, den = num.exquo(common), den.exquo(common)
    deriv = num.diff()*den-num*den.diff()
    assert deriv.LC() > 0
    start = next(k for k in count(2) if min(deriv.shift(k).all_coeffs())>0)
    def margin(k):
        return Fraction(int(num.eval(k)),int(den.eval(k)))
    best,k = min((margin(k),k) for k in range(2,start+1))
    # Also test the minimum directly as a lower bound for continuous q >= 2.
    gap = (best.denominator*num-best.numerator*den).shift(2)
    print(name,"positive derivative certificate from",start,
          "; integer minimum at",k, "=",best,
          "; lower bound certified on real ray by coefficient signs:",
          min(gap.all_coeffs())>=0, flush=True)
    minima.append((best,k,name))
print("sharp global integer minimum:",min(minima))
```
