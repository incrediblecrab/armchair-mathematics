```python
from collections import defaultdict
from itertools import combinations
from math import isqrt
import sympy as s

x = s.symbols("x")
def phi(n):
    return s.cyclotomic_poly(n, x, polys=True).set_domain(s.ZZ)

# Independently recover the four surviving unit remainders using integer
# resultants only. phi(n) >= sqrt(n/2) makes this totient fiber exhaustive.
J = [n for n in range(2, 2*12**2+1) if s.totient(n) == 12]
P = {n: phi(n) for n in J}
patterns = defaultdict(set)
for n, m in combinations(J, 2):
    S = P[n] + P[m]
    a, b = int(S.eval(1)), int(S.eval(-1))
    for u in range(1, isqrt(a)+1):
        for v in range(1, isqrt(b)+1):
            if a % (u*u) == b % (v*v) == 0 and (u-v) % 2 == 0:
                patterns[u, v].update((n,m))

def inside_two(f):
    a = [z * 2**(len(f)-1-i) for i,z in enumerate(f)]
    while len(a) > 1:
        u,v = a[0],a[-1]
        if abs(v) >= u:
            return False
        a = [u*a[i]-v*a[-1-i] for i in range(len(a)-1)]
    return True

units = defaultdict(list)
for (u,v), indices in sorted(patterns.items()):
    for A in range(-7,8):
        for E in range(-7,8):
            for B in range(-20,21):
                f = (1,A,B,(u-v)//2-A-E,(u+v)//2-2-B,E,1)
                if f == f[::-1] or not inside_two(f) or not inside_two(f[::-1]):
                    continue
                F = s.Poly.from_list(f,x,domain=s.ZZ)
                for n in sorted(indices):
                    if F.resultant(P[n]) != 1:
                        continue
                    if F.is_irreducible and F.count_roots(-s.oo,s.oo) == 0:
                        rem = P[n].rem(F)
                        assert F.resultant(rem) == 1
                        units[f].append((n,rem.as_expr()))
print("Complete totient-12 fiber:", J)
for f, entries in sorted(units.items()):
    print("f descending:", f, "exact (index,remainder):", entries)
print("Distinct f:", len(units), "unit entries:", sum(map(len,units.values())),
      "same-f pairs:", sum(len(t)*(len(t)-1)//2 for t in units.values()))

H = phi(21) + phi(42)
H = H.exquo_ground(2)
for r,k in [(21,1),(63,3)]:
    G = H.compose(s.Poly(x**k,x,domain=s.ZZ))
    assert 2*G == phi(r)+phi(2*r)
    print("mirror", (r,2*r), "residual = 2 H(x^%d)" % k,
          "H =", H.as_expr(), "irreducible over Q:", G.is_irreducible,
          "cyclotomic:", G.is_cyclotomic)
```
