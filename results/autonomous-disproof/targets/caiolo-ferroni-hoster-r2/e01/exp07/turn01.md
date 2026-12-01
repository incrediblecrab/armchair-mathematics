```python
from functools import cache
import sympy as sp

q, m = sp.symbols("q m")
P = lambda x: sp.Poly(x, q, domain=sp.ZZ)
zero, one, Q = P(0), P(1), P(q)

@cache
def gaussian(n, k):
    if not 0 <= k <= n:
        return zero
    if k == 0 or k == n:
        return one
    return gaussian(n-1, k-1) + Q**k * gaussian(n-1, k)

@cache
def flags(kind, s, mask, added):
    if not mask:
        return one
    j = mask.bit_length()
    rest = mask ^ (1 << (j-1))
    def below(t):
        return flags(t, j, rest, added)
    if kind == "G":
        return gaussian(s, j) * below("G")
    if kind == "C":  # rational rank s-1 geometry plus one coloop
        return gaussian(s-1, j)*below("G") + gaussian(s-1, j-1)*below("C")
    containing = gaussian(s-2, j-2)
    result = (gaussian(s, j) - containing)*below("G")
    if j >= 2:
        result += containing*below("M")
    return result + added*Q**(2*(j-1))*gaussian(s-2, j-1)*below("C")

def gamma(added):
    h = [flags("M", 6, mask, added) for mask in range(32)]
    for bit in (1, 2, 4, 8, 16):
        for mask in range(32):
            if mask & bit:
                h[mask] -= h[mask ^ bit]
    return [sum((h[31 ^ S] for S in range(16)
                 if not (S & (S << 1)) and S.bit_count() == k), zero)
            for k in range(3)]

base = gamma(0)
slope = [v-u for u, v in zip(base, gamma(1))]
assert gamma(2) == [u+2*v for u,v in zip(base,slope)]
a,b,c = base
d,e,f = slope
D = [b*b-4*a*c, 2*b*e-4*(a*f+c*d), e*e-4*d*f]
for name, polys in [("Gamma at m=0", base), ("Gamma slope", slope),
                    ("Delta coefficients, ascending in m", D)]:
    print(name)
    for p in polys:
        print(sp.factor(p.as_expr()))

for i,p in enumerate(D):
    shifted = p.shift(2)
    print("Delta coefficient", i, ": [q^0] at q=2,", shifted.nth(0),
          "; min coefficient in q-2,", min(shifted.all_coeffs()))

def negative_witness(C,B,A):
    val = lambda n: C+B*n+A*n*n
    if val(1) < 0:
        return 1
    if A < 0 or (A == 0 and B < 0):
        hi = 2
        while val(hi) >= 0:
            hi *= 2
    elif A > 0:
        v = max(1, (-B)//(2*A))
        hi = min((v, v+1), key=val)
        if val(hi) >= 0:
            return None
    else:
        return None
    lo = 1
    while hi-lo > 1:
        mid = (lo+hi)//2
        if val(mid) < 0:
            hi = mid
        else:
            lo = mid
    return hi

print("q=2: Gamma constant/slope", [(u.eval(2),v.eval(2)) for u,v in zip(base,slope)])
powers = set()
for p in sp.primerange(2, 10001):
    n = p
    while n <= 10000:
        powers.add(n)
        n *= p
for n in sorted(powers):
    C,B,A = (int(p.eval(n)) for p in D)
    k = negative_witness(C,B,A)
    if k is not None:
        g = [int(u.eval(n)+k*v.eval(n)) for u,v in zip(base,slope)]
        print("COUNTEREXAMPLE q,m =", n,k, "Gamma =", g,
              "Delta =", g[1]**2-4*g[0]*g[2])
        break
else:
    print("No negative discriminant for any m>=1 at all",
          len(powers), "prime powers q<=10000.")
```
