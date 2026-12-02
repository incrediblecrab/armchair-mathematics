```python
from math import comb
from itertools import product
from sympy import ZZ
from sympy.polys.rings import ring

R, q, s = ring("q,s", ZZ)
O, I = R.zero, R.one

T = sorted((t for t in product(range(2), range(4), range(4))
            if t != (1, 0, 0)), key=lambda t: (sum(t), t))
rank = list(map(sum, T))
n = len(T)
assert n == 31 and T[0] == (0, 0, 0) and T[-1] == (1, 3, 3)

def gauss(b, a, v):
    if not 0 <= a <= b:
        return O
    if a == 0 or a == b:
        return I
    return sum((v**k for k in range(b)), O)  # b <= 3

Z = [[O for _ in T] for _ in T]
for i, (kind, a, b) in enumerate(T):
    for j, (target, c, d) in enumerate(T):
        if kind <= target:
            z = gauss(c, a, q) * gauss(d, b, s)
            Z[i][j] = z * q**a * s**b if kind < target else z

# Row i, column j sums over type-i subflats of a fixed type-j flat.
# Thus convolution is ordinary matrix multiplication, in the stated order.
mu = [[O for _ in T] for _ in T]
H = [[I]]
for j in range(n):
    mu[j][j] = I
    for i in range(j):
        if Z[i][j]:
            mu[i][j] = -sum((mu[i][k] * Z[k][j] for k in range(i, j)
                              if mu[i][k] and Z[k][j]), O)
    if j == 0:
        continue
    h = [O for _ in range(rank[j])]
    for i in range(j):
        if not Z[i][j]:
            continue
        d = rank[j] - rank[i]
        # Signed reverse characteristic kernel = (-1)^d (mu^rev Z)[i,j].
        c = [O for _ in range(d + 1)]
        for k in range(i, j + 1):
            if mu[i][k] and Z[k][j]:
                c[rank[k] - rank[i]] += (-1)**d * mu[i][k] * Z[k][j]
        assert sum(c, O) == O
        # Divide by x-1, then solve H * bar(kernel) = -Id.
        quotient_coeff = O
        for ell in range(d):
            quotient_coeff = quotient_coeff - c[ell]
            for m, hm in enumerate(H[i]):
                h[m + ell] += hm * quotient_coeff
    H.append(h)

h = H[-1]
assert h == h[::-1] and h[0] == (q*s)**6 - (q*s)**3
g = []
for k in range(4):
    g.append(h[k] - sum((comb(6-2*j, k-j)*g[j] for j in range(k)), O))

def subst(f, a, b):
    return sum((int(c)*a**i*b**j for (i,j), c in f.items()), 0)

def disc(g):
    d, c, b, a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

D = disc(g)
print("gamma bidegrees and term counts:",
      [(p.degree(q), p.degree(s), len(p)) for p in g])
for a,b in [(2,2), (2,3), (2,16), (7,81)]:
    v = [subst(p,a,b) for p in g]
    print("q,s =", a,b, "gamma ascending =", v, "discriminant =", disc(v))

assert all(D.get((j,i),0) == c for (i,j),c in D.items())
print("discriminant bidegree:", D.degree(q), D.degree(s))
for name, a, b in [("rectangle q=2+u,s=2+v", 2+q, 2+s),
                   ("ordered sector q=2+u,s=q+v", 2+q, 2+q+s)]:
    shifted = [subst(p,a,b) for p in g]
    ds = disc(shifted)
    coeff = list(map(int, ds.values()))
    print(name, "D terms =", len(coeff), "negative =", sum(c<0 for c in coeff),
          "min =", min(coeff), "constant =", ds.get((0,0),0),
          "gamma coefficient minima =", [min(map(int,p.values())) for p in shifted])
    if min(coeff) > 0 and ds.get((0,0),0) > 0:
        print("Exact positivity certificate covers the entire family.")
        break
else:
    from sympy import primerange
    pp = sorted({int(p)**k for p in primerange(2,257) for k in range(1,9)
                 if int(p)**k <= 256} | {2**16, 2**32, 3**20, 5**24})
    hits = [(a,b) for i,a in enumerate(pp) for b in pp[i:]
            if disc([subst(p,a,b) for p in g]) < 0]
    print("Prime powers sampled:", len(pp), "negative pairs:", hits[:12])
    if hits:
        a,b = hits[0]
        v = [subst(p,a,b) for p in g]
        print("candidate", a,b, "gamma", v, "discriminant", disc(v))
```
