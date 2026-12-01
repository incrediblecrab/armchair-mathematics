```python
from math import comb, factorial
from functools import lru_cache
import sympy as S

t, z = S.symbols("t z")  # z = m - 3

@lru_cache(None)
def gamma(q, m):
    B = [[1]]
    for a in range(1, 8):
        B.append([1] + [B[-1][b-1] + q**b * B[-1][b]
                        for b in range(1, a)] + [1])
    # Each entry is (lower flat type, multiplicity times absolute Mobius).
    lower = [[(0, 1)], [(0, 1), (1, 1)], [(0, m-1), (1, m), (2, 1)]]
    D = {}
    for a in range(8):
        for f in range(3):
            n = a + f
            h = [0] * max(1, n)
            h[0] = q**comb(a, 2) * lower[f][0][1]
            for b in range(a+1):
                scale = B[a][b] * q**comb(a-b, 2)
                for g, u in lower[f]:
                    d = a-b+f-g
                    if d < 2:
                        continue
                    for j, v in enumerate(D[b, g]):
                        w = scale*u*v
                        for i in range(1, d):
                            h[j+i] += w
            D[a, f] = h
    h = D[7, 2][:]
    c = []
    for i in range(5):
        c.append(h[i])
        for j in range(9-2*i):
            h[i+j] -= c[-1]*comb(8-2*i, j)
    assert not any(h)
    return tuple(c)

def poly(c, var):
    return S.Poly.from_list(list(reversed(c)), gens=var, domain=S.ZZ)

def variations(signs):
    a = [v for v in signs if v]
    return sum(i != j for i, j in zip(a, a[1:]))

def sturm(c):
    f = poly(c, t).sqf_part().to_field()
    seq = f.sturm()
    left = [int(S.sign(p.LC()))*(-1)**p.degree() for p in seq]
    right = [int(S.sign(p.eval(0))) for p in seq]
    return f.degree(), variations(left), variations(right), left, right

# Recover ordinary power coefficients from values at 0,1,...,n.
# The factorial divisions are exact for polynomials over Z.
def powers(vals):
    dif = list(vals)
    a = []
    while dif:
        u, r = divmod(dif[0], factorial(len(a)))
        assert r == 0
        a.append(u)
        dif = [v-u for u, v in zip(dif, dif[1:])]
    p = [a[-1]]
    for k in reversed(range(len(a)-1)):
        p = [a[k]-k*p[0]] + [p[j-1]-k*p[j] for j in range(1, len(p))] + [p[-1]]
    return p

@lru_cache(None)
def boundaries(q):
    c = gamma(q, 3)
    slope = [b-a for a, b in zip(c, gamma(q, 4))]
    def at(j):
        return [v+j*w for v, w in zip(c, slope)]
    assert tuple(at(6)) == gamma(q, 9)
    assert all(at(j)[4] != 0 for j in range(7))
    # Quartic discriminant is homogeneous of degree six in its coefficients.
    disc = powers([int(poly(at(j), t).discriminant()) for j in range(7)])
    return disc, [c[4], slope[4]]

for q in (2, 3, 4, 5, 7, 8, 9, 16, 32, 64, 256, 65536):
    disc, lead = boundaries(q)
    boundary = (poly(disc, z)*poly(lead, z)).sqf_part()
    intervals = boundary.intervals(inf=0, eps=S.Rational(1, 8))
    # Include integer boundaries and representatives of every cell with integers.
    sample = {0}
    for (lo, hi), _ in intervals:
        sample.update(range(max(0, int(S.floor(lo))-1), int(S.ceiling(hi))+2))
    results = set()
    for j in sorted(sample):
        c = gamma(q, j+3)
        deg, vl, vr, sl, sr = sturm(c)
        results.add((deg, vl, vr))
        if vl-vr < deg:
            print("COUNTEREXAMPLE PG(6,q) + U(2,m):", q, j+3,
                  "Gamma ascending", c, "Sturm", (deg, vl, vr, sl, sr))
            raise SystemExit
    print("q", q, "boundary isolators in m-3 >= 0", intervals,
          "(square-free degree,V(-inf),V(0))", sorted(results))
    if q == 2:
        print("q=2,m=3 Gamma ascending", gamma(2, 3), "Sturm", sturm(gamma(2, 3)))
        print("q=2 Gamma slope in m", tuple(b-a for a,b in zip(gamma(2,3),gamma(2,4))))
        print("q=2 all boundary isolators in m-3", boundary.intervals(eps=S.Rational(1, 32)))

# Test the whole parameter rectangle, not only the listed field orders.
# deg_q D(a,f) <= C(a,2), since deg_q [a choose b]_q = b(a-b).
# Thus deg_q Disc <= 6*21 and deg_q LC <= 21. D is affine in m:
# below the line top it is m-independent, and top-to-top transitions have weight 1.
for name, which, bound in (("discriminant", 0, 126), ("leading coefficient", 1, 21)):
    rows = [boundaries(q)[which] for q in range(2, bound+3)]
    columns = [powers(col) for col in zip(*rows)]  # q-2 and m-3 ordinary powers
    check_q = bound+5
    assert [sum(v*(check_q-2)**i for i,v in enumerate(col)) for col in columns] == boundaries(check_q)[which]
    print(name, "shifted monomials by power of m-3:",
          [(j, sum(v>0 for v in col), sum(v<0 for v in col),
            max((i for i,v in enumerate(col) if v), default=-1))
           for j,col in enumerate(columns)],
          "constant term positive:", columns[0][0] > 0)
```
