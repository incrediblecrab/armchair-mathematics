```python
from itertools import product
import sympy as sp

t = sp.symbols("t")
n = 4*t**2
N = n - 3
k = 2*t**2 - t
ell = n - k

# Scale C(N,k-3),...,C(N,k) by the same positive factor for every t >= 2.
weights = [k*(k-1)*(k-2), ell*k*(k-1), ell*(ell-1)*k,
           ell*(ell-1)*(ell-2)]
common = sp.factor(sp.gcd_list(weights))
weights = [sp.cancel(w/common) for w in weights]
print("Common factor:", common, "; primitive weights:", weights)

# d[j] = F(h+x+j) - F(h+N-x-j). Check all possible one-window relations
# symbolically, including isolated integer roots of nonzero polynomials.
identities, exceptions = [], []
for d in product((-1, 0, 1), repeat=4):
    p = sp.Poly(sum((-1)**j * weights[j] * d[j] for j in range(4)), t)
    if p.is_zero:
        identities.append(d)
    else:
        for root in p.ground_roots():
            if root.is_integer and root >= 2:
                exceptions.append((int(root), d))
print("Identical zero relations:", identities)
print("Additional (integer t >= 2, relation) pairs:", sorted(exceptions))

# A nonzero binary difference fixes both endpoint bits. The labels below
# denote offsets from x on the left and from ell on the right.
compatible = []
for d0, d1 in product(identities, repeat=2):
    forced = {}
    ok = True
    for h, d in enumerate((d0, d1)):
        for j, v in enumerate(d):
            if v:
                for pos, bit in [(("L", h+j), int(v > 0)),
                                 (("R", h-j), int(v < 0))]:
                    if forced.setdefault(pos, bit) != bit:
                        ok = False
    if ok and any(d0) and any(d1):
        compatible.append((d0, d1))
print("Pairs with both exceptions active surviving shared-bit constraints:", compatible)

# For G supported at k-1,k,ell-1,ell, compute S_h / ((-1)^k C(n,k)).
# C(n-3,b-a)/C(n,b) = (b)_a (n-b)_(3-a) / (n)_3,
# with falling factorials; C(n,ell)=C(n,k), and ell and k have the same parity.
ratios = []
for h in range(4):
    value = sum((-1)**(a % 2) * sp.ff(b, a) * sp.ff(n-b, 3-a)
                for b in (k, ell) for a in (h, h+1)) / sp.ff(n, 3)
    ratios.append(sp.factor(value))
print("G: normalized window sums:", ratios)
print("G: normalized S3 times (k+1)(ell+1):",
      sp.factor(ratios[3]*(k+1)*(ell+1)))

# Since C(n,k) >= C(n,2), positive coefficients here certify |S3(G)| > 1.
u = sp.symbols("u")
gap = sp.Poly((n*(n-1) - (k+1)*(ell+1)).subs(t, u+2), u)
print("n(n-1)-(k+1)(ell+1) at t=u+2:", gap.as_expr())
```
