```python
import sympy as sp
from sympy.polys.rings import ring

R, q, n = ring("q,n", sp.QQ)
Q, N = q.as_expr(), n.as_expr()
one, zero = R.one, R.zero
types = [(a, j) for a in range(4) for j in range(4)]

def extensions(A, B):
    a, j = A
    b, k = B
    if b < a or k < j:
        return zero
    m, h = 3-a, b-a
    gauss = one if h in (0, m) else sum((q**i for i in range(m)), zero)
    proj = one
    if k < 3:
        for i in range(k-j):
            proj *= n-j-i
        proj *= sp.QQ(1, int(sp.factorial(k-j)))
    return gauss * q**((3-b)*(k-j)) * proj

Z = {(A, B): extensions(A, B) for A in types for B in types}
ends = [{(0, 0): one}]
flags = [one]
for mask in range(1, 32):
    r = mask.bit_length()
    prev = ends[mask ^ (1 << (r-1))]
    row = {B: sum((v*Z[A, B] for A, v in prev.items()), zero)
           for B in types if sum(B) == r}
    ends.append(row)
    flags.append(sum(row.values(), zero))

beta = flags[:]
for i in range(5):
    for m in range(32):
        if m & (1 << i):
            beta[m] -= beta[m ^ (1 << i)]
G = [sum((beta[31 ^ s] for s in range(16)
          if not (s & (s << 1)) and s.bit_count() == k), zero)
     for k in range(3)]
D = G[1]**2 - 4*G[0]*G[2]
e = min(i for i, j in D)
P = R.from_dict({(i-e, j): 4*c for (i, j), c in D.items()})
print("Gamma coefficients, each in descending powers of n:")
for g in G:
    print([sp.factor(c) for c in sp.Poly(g.as_expr(), N).all_coeffs()])
print("P = 4*Delta/q**%d; bidegree:" % e, P.degree(q), P.degree(n))

def value(p, a, b):
    return sum(sp.Rational(c.numerator, c.denominator)*a**i*b**j
               for (i, j), c in p.items())

def sample(a, b):
    print("(q,n) =", (a, b), "Gamma =", tuple(value(g, a, b) for g in G),
          "Delta =", value(D, a, b))

sample(5, 4)
sample(5, 5)
sample(11, 11)

def shift(p, a, b):
    return sum((c*a**i*b**j for (i, j), c in p.items()), zero)

certified = False
for label, a, b in [("q=5+u,n=4+v", 5+q, 4+n),
                     ("q=4+u+v,n=4+v", 4+q+n, 4+n)]:
    T = shift(P, a, b)
    neg = sum(c < 0 for c in T.values())
    print(label, "nonzero coefficients =", len(T), "negative =", neg,
          "constant =", T.get((0, 0), 0))
    if not neg and T.get((0, 0), 0) > 0:
        print("by v-degree: (degree, number of terms, smallest nonzero coefficient)")
        for j in range(T.degree(n)+1):
            cs = [c for (i, k), c in T.items() if k == j]
            if cs:
                print(j, len(cs), min(cs))
        certified = True
        break

if not certified:
    coeffs = [sp.Poly(c, Q) for c in sp.Poly(P.as_expr(), N).all_coeffs()]
    tested = 0
    for a in list(sp.primerange(5, 1000)) + [1009, 10007, 100003, 1000003]:
        p = sp.Poly.from_list([c.eval(a) for c in coeffs], gens=N)
        roots = p.intervals(eps=sp.Rational(1, 8))
        candidates = {4, a}
        for (lo, hi), mult in roots:
            candidates.update(range(int(sp.floor(lo))-1, int(sp.ceiling(hi))+2))
        bad = sorted(b for b in candidates if 4 <= b <= a and p.eval(b) < 0)
        tested += 1
        if a in (5, 11, 101, 1009) or bad:
            print("q =", a, "quartic root isolators =", roots, "negative witnesses =", bad)
        if bad:
            sample(a, bad[0])
            break
    print("prime specializations tested:", tested)
```
