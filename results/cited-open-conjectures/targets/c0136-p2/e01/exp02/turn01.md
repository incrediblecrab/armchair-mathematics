```python
from functools import cache
from fractions import Fraction
from math import comb, factorial

G, N = 51, 30
primes = [p for p in range(2, 2*G+2)
          if all(p % q for q in range(2, int(p**0.5)+1))]

def minkowski(g):
    t = 1
    for p in primes:
        q = 2*g // (p-1)
        while q:
            t *= p**q
            q //= p
    return t

# Store each genus-g rational as an integer times 1/T[g].
T = [minkowski(g) for g in range(G+1)]
def exact_div(x, y):
    q, r = divmod(x, y)
    assert r == 0, (x, y)
    return q

split_scale = [[exact_div(T[g], T[h]*T[g-h]) for h in range(g+1)]
               for g in range(G+1)]
core = {}

@cache
def S(z, a, b, m):
    # T[g] * <tau_0^z tau_a tau_b tau_2^m>; a or b = 0 means absent.
    g = exact_div(3-z + max(0, a-1) + max(0, b-1) + m, 3)
    n = z + bool(a) + bool(b) + m
    if g == 0:
        return (exact_div(factorial(n-3), factorial(a)*factorial(b)*2**m)
                if n >= 3 else 0)
    assert g > 0
    if a == 1 or b == 1:
        if g == 1 and n == 1:
            return T[1]//24
        return (2*g+n-3) * (S(z, 0, b, m) if a == 1 else S(z, a, 0, m))
    if z:
        v = (S(z-1, a-1, b, m) if a else 0)
        v += S(z-1, a, b-1, m) if b else 0
        if m:
            # String hits a two, then dilaton removes the resulting one.
            if g == 1 and n == 2:
                v += m*(T[1]//24)
            else:
                v += m*(2*g+n-4)*S(z-1, a, b, m-1)
        return v
    if n == 0:
        assert g == 1
        return 0
    return core[g, n, max(0, min(a,b)-2)]

for g in range(2, G+1):
    core[g, 1, 0] = exact_div(T[g], 24**g * factorial(g))
    lower = exact_div(T[g], 12*T[g-1])
    for n in range(2, min(N, 3*g-3)+1):
        m, excess = n-2, 3*g-3-n
        C = [comb(m, l) for l in range(m+1)]
        for k in range(excess//2+1):
            a, b = 2+excess-k, 2+k
            # Theorem 1.2 with distinguished mark a+1 on the left of each split.
            rhs = lower*S(4, a+1, b, m)
            for l in range(2, m+1, 3):  # b on left; l twos on right
                h = (1+l)//3
                rhs += (C[l]*split_scale[g][h]
                        * S(2, a+1, b, m-l)*S(2, 0, 0, l))
            for l in range((-b) % 3, m+1, 3):  # b on right
                h = (b+l)//3
                rhs += (C[l]*split_scale[g][h]
                        * S(2, a+1, 0, m-l)*S(2, b, 0, l))
            v = exact_div(rhs, 2*g+n-1) - S(0, a+1, b-1, m)
            if m:
                v -= m*(2*g+n-3)*S(0, a+1, b, m-1)
            assert v > 0
            core[g, n, k] = v

assert Fraction(S(0, 3, 2, 0), T[2]) == Fraction(29, 5760)
assert Fraction(S(0, 2, 2, 1), T[2]) == Fraction(7, 240)

# Independent two-point coefficient check at each target genus.
for g in (49, 50, 51):
    d = (3*g-1)//2
    two_point = sum(Fraction((-1)**i * comb(3*g-2*i-1, d-i),
                             8**i * (2*i+1)*factorial(i)
                             * 24**(g-i)*factorial(g-i))
                    for i in range(g+1))
    assert Fraction(S(0, 3*g-1-d, d, 0), T[g]) == two_point

for g in (49, 50, 51):
    m = 3*g-125
    for a, b in ((62, 62), (63, 61), (64, 60)):
        I = Fraction(S(0, a, b, m), T[g])
        den, e = I.denominator, 0
        while den % 5 == 0:
            den //= 5
            e += 1
        residue = I.numerator * pow(den, -1, 125) % 125
        print(f"g={g} (a,b,m)={(a,b,m)} e={e} bound={g//2} "
              f"5^e*I mod 125={residue}", flush=True)
        if e > g//2:
            print("COUNTEREXAMPLE:", I, flush=True)
```
