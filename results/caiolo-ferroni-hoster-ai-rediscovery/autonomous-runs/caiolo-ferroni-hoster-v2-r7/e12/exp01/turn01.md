```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import comb
import sympy as sp

t = sp.Symbol("t")

def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm_certificate(g):
    P = sp.Poly.from_list(list(reversed(g)), t, domain=sp.ZZ).primitive()[1]
    D = P.gcd(P.diff())
    S = P.exquo(D)
    chain = [S]
    if S.degree():
        chain.append(S.diff())
        while True:
            a, b = chain[-2:]
            # Positive leading coefficient makes prem a positive multiple of rem.
            rem = -a.prem(b if b.LC() > 0 else -b)
            if rem.is_zero:
                break
            chain.append(rem.primitive()[1])
    vm = variations([f.LC() * (-1)**f.degree() for f in chain])
    vz = variations([f.TC() for f in chain])
    return int(P.degree()), int(S.degree()), vm, vz

def gamma(h):
    m = len(h) - 1
    residual = list(h)
    g = []
    for j in range(m // 2 + 1):
        a = residual[j]
        g.append(a)
        for i in range(m - 2*j + 1):
            residual[j+i] -= a * comb(m-2*j, i)
    assert not any(residual) and g[0] > 0 and min(g) >= 0
    while g[-1] == 0:
        g.pop()
    return tuple(g)

def run_field(q):
    squares = {i*i % q for i in range(1, q)}
    nu = next(i for i in range(2, q) if i not in squares)
    minus = 1 if q-1 in squares else -1

    def qi(g):
        return (q**g - 1) // (q-1)

    @cache
    def gaussian(k, g):
        if g == 0 or g == k:
            return 1
        return gaussian(k-1, g-1) + q**g * gaussian(k-1, g)

    @cache
    def norms(n, eps):
        if n == 0:
            assert eps == 1
            return (1,) + (0,)*(q-1)
        prev = norms(n-1, 1)
        a = 1 if eps == 1 else nu
        shifts = [a*v*v % q for v in range(q)]
        return tuple(sum(prev[(b-s) % q] for s in shifts) for b in range(q))

    # U = (dimension, radical dimension, determinant character of quotient).
    types = [(k, a, eps) for k in range(17) for a in range(k+1)
             for eps in ((1,) if k == a else (1, -1))]
    C = {}
    retained = set()
    for U in types:
        k, a, eps = U
        n = k-a
        N = norms(n, eps)
        assert sum(N) == q**n
        if n == 0 or N[0] > 1:
            retained.add(U)
        row = Counter()
        if a:
            row[k-1, a-1, eps] += q**n * qi(a)
        iso, rem = divmod(N[0]-1, q-1)
        assert rem == 0
        if iso:
            row[k-1, a+1, minus*eps] += iso
        for char, value in ((1, 1), (-1, nu)):
            count, rem = divmod(N[value], 2)
            assert rem == 0
            if count:
                row[k-1, a, eps*char] += count
        assert sum(row.values()) == qi(k) and all(V in C for V in row)
        C[U] = row

    F, H, mu = {}, {}, {}
    points = {}
    for U in types:
        k, a, eps = U
        layers = [{U: 1}]
        for gap in range(1, k+1):
            paths = Counter()
            for W, m in layers[-1].items():
                for V, c in C[W].items():
                    paths[V] += m*c
            divisor = qi(gap)
            assert all(v % divisor == 0 for v in paths.values())
            layers.append({V: v//divisor for V, v in paths.items()})
            assert sum(layers[-1].values()) == gaussian(k, gap)
        if k:
            points[U] = layers[k-1].get((1, 1, 1), 0)
            assert (q-1)*points[U] == q**a * norms(k-a, eps)[0] - 1
        if U not in retained:
            continue
        if k == 0:
            F[U], H[U], mu[U] = [1], [1], 1
            continue

        # Proposition 4.6, then both identities for H* in Proposition 4.7.
        f, shift, alt = ([0]*(k+1) for _ in range(3))
        mob = 0
        for gap in range(1, k+1):
            subtotal = [0]*(k-gap+1)
            for V, count in layers[gap].items():
                if V in retained:
                    mob -= count * mu[V]
                    for i, b in enumerate(F[V]):
                        subtotal[i] += count*b
            for i, b in enumerate(subtotal):
                b *= (-1)**gap
                shift[i+gap] += b
                alt[i] += b
                for j in range(gap+1):
                    f[i+j] -= b
        h = [b+c for b, c in zip(f, shift)]
        assert h[-1] == 0 and f == f[::-1]
        h.pop()
        assert h == h[::-1] and h[0] == (-1)**k * mob
        assert [0]+h == [b+c for b, c in zip(f, alt)]
        F[U], H[U], mu[U] = f, h, mob

    results = []
    for r in range(9, 17):
        if r % 2:
            # Nonsquare rescaling exchanges determinant classes in odd rank.
            assert H[r, 0, 1] == H[r, 0, -1]
        for eps in ((1,) if r % 2 else (1, -1)):
            U = (r, 0, eps)
            kind = "odd" if r % 2 else ("split" if eps == minus**(r//2) else "nonsplit")
            key = (q, r, kind)
            g = gamma(H[U])
            cert = sturm_certificate(g)
            results.append((key, g, cert))
            if key == (3, 9, "odd") or cert[2]-cert[3] < cert[1]:
                print("EXPLICIT", key, "last diagonal entry", 1 if eps == 1 else nu,
                      "isotropic points", points[U], "mu", mu[U],
                      "gamma ascending", g, "(degG,degS,Vminus,Vzero)", cert, flush=True)
    return results

rows = [row for q in (3, 5, 7, 17) for row in run_field(q)]
assert len(rows) == 48
for r in range(9, 17):
    print("rank", r, "certificate frequencies",
          dict(Counter(c for (_, k, _), g, c in rows if k == r)))
print("Sturm deficits:", sum(vm-vz < ds for _, _, (d, ds, vm, vz) in rows),
      "negative gamma roots counted separately by case:",
      sum(vm-vz for _, _, (d, ds, vm, vz) in rows))
ratios = [(min((Fraction(g[i]**2, g[i-1]*g[i+1]), i)
               for i in range(1, len(g)-1)), key) for key, g, _ in rows]
print("factor-four passes", sum(v >= 4 for (v, i), key in ratios), "of", len(rows))
(v, i), key = min(ratios)
print("smallest adjacent coefficient ratio", v, "index", i, "case", key)
```
