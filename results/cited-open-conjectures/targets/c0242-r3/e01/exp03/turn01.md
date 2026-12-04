```python
from collections import Counter
from fractions import Fraction
from math import comb
import sympy as sp

t = sp.symbols("t")
T = sp.Poly(t, t, domain=sp.ZZ)
one = T**0
N = 4*T**2
a = 2*T**2 - T

def tests(x):
    return x**2 - N, x**4 - (6*N - 8)*x**2 + 3*N*(N - 2)

center = tests(2*T)
left, right = {}, {}
ln = ld = rn = rd = one
for i in range(15):
    ln, ld = ln*(a-i), ld*(N-a+i+1)
    rn, rd = rn*(N-a-i), rd*(a+i+1)
    s = i+1
    if s >= 3 and s % 2:
        left[s] = ln, ld, tests(2*(T+s))
        right[s] = rn, rd, tests(2*(T-s))

hist, hits = Counter(), []
for p, (ln, ld, kl) in left.items():
    for q, (rn, rd, kr) in right.items():
        den = ld*rd
        nums = [den*c - ln*rd*l - rn*ld*r
                for c, l, r in zip(center, kl, kr)]
        h = nums[0].gcd(nums[1])
        h = h.exquo(h.gcd(den)).primitive()[1]
        hist[h.degree()] += 1
        if (p, q) in [(3, 3), (3, 5), (15, 15)]:
            print("reduced gcd", p, q, sp.factor(h.as_expr()))
        for z in h.ground_roots():
            if z.is_Integer and z >= 48 and z % 3 == 0 and q < z and 2*z*z-z-p >= 1:
                hits.append((p, q, int(z)))
print("ordered gap pairs", sum(hist.values()), "gcd degree counts", sorted(hist.items()))
print("admissible integer common roots", hits)

# Independently compare both reduced tests to Lemma 3.1 on the actual support.
v = 48
M, n = 4*v*v, 4*v*v-1
b = M//2-v
for offsets in [(0,), (-3, 0, 3)]:
    support = {k for s in offsets for r in [b+s] for k in (r-1, r, M-r-1, M-r)}
    norm = Fraction(2*(-1)**b*comb(M, b), M)
    pairings = []
    for j in range(5):
        def test(y):
            return y**3-(3*M-5)*y if j == 3 else y**j
        pairings.append(sum((-1)**k*comb(n,k)*test(n-2*k) for k in support)/norm)
    expected = []
    for j in (0, 1):
        expected.append(sum(Fraction((-1)**abs(s)*comb(M,b+s), comb(M,b)) *
                            int(tests(2*(T-s))[j].eval(v)) for s in offsets))
    assert pairings == [0, expected[0], 0, expected[1], 0]
    print("t=48 offsets", offsets, "normalized pairings degrees 0..4",
          [str(x) for x in pairings])
```
