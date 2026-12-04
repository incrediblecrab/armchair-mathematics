```python
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod

def prime(n):
    return n >= 2 and all(n % t for t in range(2, isqrt(n) + 1))

def benchmark(N):
    return [i for i in range(N) if isqrt(1 + 24*i)**2 == 1 + 24*i]

def pair_cap(h):
    # h = floor(H/P): differences give at most h//2 values of k,
    # sums at most h+1.
    return h//2 + h + 1

for N, D in [(247, 120120), (222, 2042040)]:
    W = N - 1
    bases = [p for p in range(3, 100) if prime(p) and D % p][:5]
    Pmin = prod(bases)
    h = isqrt(W*D // Pmin)
    b = len(benchmark(N))
    need = b + 1 - 2**4
    assert Pmin > W**2 and pair_cap(h) < need
    print("five-factor:", dict(N=N, D=D, benchmark=b, bases=bases, Pmin=Pmin,
          H2_over_P2_at_most=str(Fraction(W*D, Pmin)), floor_H_over_P_at_most=h,
          pairs_at_most=pair_cap(h), pairs_needed=need))

# For seven distinct prime bases, the four largest ordered prime powers
# are at least the fourth through seventh smallest eligible primes.
Pmin = prod([13, 17, 19, 23])
for N in (57, 100):
    W = N - 1
    b = len(benchmark(N))
    s = b + 1 - 2**3
    h = next(t for t in range(s + 1) if pair_cap(t) >= s)
    assert Pmin > W**2
    original = Fraction(24*W, h*h)

    # A fixed k gives D^2 d^2 = 16 k^2 a mod P, hence at most one
    # d in [1,W], then just one pair via its two endpoint formulas.
    # Therefore s pairs require s distinct positive k. Each kP is
    # either a half-sum or a half-difference, so the largest root Y >= sP.
    # Since hP <= H <= Y, H(2Y-H) >= hP(2Y-hP) >= h(2s-h)P^2.
    sharper = Fraction(24*W, h*(2*s-h))
    print("seven-factor:", dict(N=N, benchmark=b, pairs_needed=s,
          Pmin=Pmin, H_over_P_at_least=h, Y_over_P_at_least=s,
          original_P_over_C_cap=str(original), sharper_P_over_C_cap=str(sharper)))
    if N == 57:
        print("original q cap:", 24*(original.numerator // original.denominator)**7)

# P/C >= the largest factor. The caps 64 (sharpened N=57) and
# 66 (original N=100) thus both reduce to this finite list.
base_of = {}
for p in range(5, 67):
    if prime(p):
        t = p
        while t <= 66:
            base_of[t] = p
            t *= p
powers = sorted(base_of)
def ratio(t):
    return Fraction(prod(t[3:]), prod(t[:3]))

windows = [tuple(powers[i:i+7]) for i in range(len(powers)-6)]
print("prime powers <=66:", powers)
print("consecutive-window minimum (allowing shared bases):",
      min((ratio(t), t) for t in windows))
valid = [t for t in combinations(powers, 7) if len({base_of[v] for v in t}) == 7]
best = min((ratio(t), t) for t in valid)
print("all distinct-base tuples:", len(valid), "exact minimum:", best,
      "at or below 66:", sum(ratio(t) <= 66 for t in valid))
assert min(map(ratio, windows)) > 66 and best[0] > 66
```
