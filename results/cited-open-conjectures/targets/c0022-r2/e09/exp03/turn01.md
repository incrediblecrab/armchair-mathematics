```python
from itertools import combinations
from fractions import Fraction
import sympy as sp

def mask(points):
    return sum(1 << (p - 1) for p in points)

for t in (1, 2):
    Q = 2**t
    m, r = 2*t + 2, 2*Q
    n = 2**m - 1
    points = range(1, n + 1)

    # Shortened primal code: evaluations of nonconstant square-free monomials.
    rows = []
    for degree in range(1, t + 1):
        for I in combinations(range(m), degree):
            mon = sum(1 << i for i in I)
            rows.append(mask(p for p in points if p & mon == mon))

    # For each target, find all minimum-weight representatives of its coset.
    # Their support union indexes exactly the neighbors one layer closer to zero.
    targets = [mask(range(1, r + 1)), mask(range(r, 2*r))]
    best, count, union = [n+1]*2, [0]*2, [0]*2
    word, delta, maxwt = 0, n+1, 0
    for i in range(1 << len(rows)):
        if i:
            word ^= rows[(i & -i).bit_length() - 1]
            delta = min(delta, word.bit_count())
        maxwt = max(maxwt, word.bit_count())
        for j, target in enumerate(targets):
            rep = word ^ target
            wt = rep.bit_count()
            if wt < best[j]:
                best[j], count[j], union[j] = wt, 1, rep
            elif wt == best[j]:
                count[j] += 1
                union[j] |= rep
    inward = [u.bit_count() for u in union]
    assert (delta, n-maxwt) == (4*Q, 4*Q-1)
    assert best == [r, r] and count == [1, r-1] and inward == [r, 2**m-r]

    # Independently build the minimum dual supports from linear subspaces.
    blocks = set()
    for basis in combinations(points, t+1):
        H = [0]
        for v in basis:
            if v in H:
                break
            H += [v ^ h for h in H]
        else:
            blocks.add(mask(p for p in H if p))
    assert all(b.bit_count() == r-1 and
               all((b & row).bit_count() % 2 == 0 for row in rows)
               for b in blocks)
    if t == 1:
        dual = [v for v in range(1, 1 << n)
                if all((v & row).bit_count() % 2 == 0 for row in rows)]
        w = min(v.bit_count() for v in dual)
        assert {v for v in dual if v.bit_count() == w} == blocks

    triples = [mask((1, 2, 3)), mask((1, 2, 4))]
    gram = [Fraction(sum((-1)**((b & s).bit_count()) for b in blocks),
                     len(blocks)) for s in triples]
    assert delta > 6 and gram[0] < gram[1]
    print(f"t={t}: n={n}, delta={delta}, D*={n-maxwt}, w={r-1}, "
          f"minimum dual supports={len(blocks)}")
    print("  distance-3 normalized projector entries (dependent, independent):",
          *map(str, gram))
    print("  layer, leader counts, inward-neighbor counts:", r, count, inward)

q = sp.symbols("Q", positive=True)
n, w, D = 4*q**2-1, 2*q-1, 4*q-1
p1 = w/n
p2 = p1*(w-1)/(n-1)
p3 = p2*(w-3)/(n-3)  # Containment of three independent vectors.
gap = sp.factor(8*(p2-p3))
x, y = 2*p1, 4*w*(n-w)/(n*(n-1))
mu = sp.factor(D*w/n)
M0 = sp.factor(D**2*y - 8*(D-1))
M1 = sp.factor((D-1)**2*y - (D-2)**2*x - 4*D + 6)
print("All t>=1: independent minus dependent projector entry =", gap)
print("mu =", mu, "; limit D*(mu-2) =", sp.limit(D*(mu-2), q, sp.oo))
s = sp.symbols("s", nonnegative=True)
for label, margin in [("M0", M0), ("M1", M1)]:
    num, den = sp.fraction(margin)
    num_shift = sp.Poly(num.subs(q, s+2), s)
    den_shift = sp.Poly(den.subs(q, s+2), s)
    assert all(c < 0 for c in num_shift.all_coeffs())
    assert all(c > 0 for c in den_shift.all_coeffs())
    print(label, "=", margin, "; limit =", sp.limit(margin, q, sp.oo))
```
