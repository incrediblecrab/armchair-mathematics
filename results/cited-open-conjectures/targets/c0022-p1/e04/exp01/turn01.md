```python
from pathlib import Path
from importlib.util import find_spec
from math import prod
import sympy as S

# Look for an offline catalogue, without downloading anything.
patterns = ("*drg*", "*distance*regular*", "*brouwer*", "*.g6", "*.s6")
print("Local catalogue candidates:",
      sorted({str(p) for pat in patterns for p in Path(".").rglob(pat)
              if p.is_file()})[:100])
print("Optional catalogue packages:",
      {p: find_spec(p) is not None for p in ("sage", "drg", "galois")})

# Start with the two diameter-seven Golay double covers, all cubic
# distance-regular arrays of diameter >= 5, and the 990-vertex sporadic cover.
# The citation on each row is for realization, not just array feasibility.
cubic = "Biggs, Boshier & Shawe-Taylor, There are only finitely many distance-regular cubic graphs"
rows = [
    ("Doubled truncated binary Golay", (22,21,20,16,6,2,1), (1,2,6,16,20,21,22), "BCN 11.3F"),
    ("Doubled binary Golay", (23,22,21,20,3,2,1), (1,2,3,20,21,22,23), "BCN 11.3E"),
    ("Shortened binary Golay", (22,21,20,3,2,1), (1,2,3,20,21,22), "BCN 11.3H"),
    ("Biggs-Smith", (3,2,2,2,1,1,1), (1,1,1,1,1,1,3), cubic),
    ("Foster", (3,2,2,2,2,1,1,1), (1,1,1,1,2,2,2,3), cubic),
    ("Tutte 12-cage", (3,2,2,2,2,2), (1,1,1,1,1,3), "incidence graph of split Cayley hexagon H(2)"),
    ("Dodecahedron", (3,2,1,1,1), (1,1,1,2,3), "skeleton of regular dodecahedron"),
    ("Desargues", (3,2,2,1,1), (1,1,2,2,3), "containment of 2- and 3-subsets of a 5-set"),
    ("Ivanov-Ivanov-Faradzev", (7,6,4,4,4,1,1,1), (1,1,1,2,4,4,6,7),
     "named 990-vertex antipodal triple cover of the M22 graph"),
]

x = S.symbols("x")
def P(f):
    return S.Poly(f, x, domain=S.QQ)

def inspect(name, bs, cs, ref):
    d, k = len(bs), bs[0]
    b, c = bs + (0,), (0,) + cs
    a = [k-b[i]-c[i] for i in range(d+1)]
    shells = [S.Integer(1)]
    for i in range(d):
        shells.append(shells[-1]*b[i]/c[i+1])
    assert min(a) >= 0 and all(z.is_Integer for z in shells)
    # Continuant for det(xI-L), with L the paper's shell tridiagonal matrix.
    p, q = P(0), P(1)
    for i in range(d+1):
        p, q = q, P(x-a[i])*q - (b[i-1]*c[i] if i else 0)*p
    roots = q.intervals(eps=S.Rational(1,10**18))
    assert len(roots) == d+1 and all(m == 1 for _,m in roots)
    assert roots[-1][0] == (k,k)
    lo, hi = roots[-2][0]
    factors = q.factor_list()[1]
    h, = [f for f,_ in factors if
          (f.eval(lo) == 0 if lo == hi else f.count_roots(lo,hi) == 1)]
    u = [P(1), P(x).mul_ground(S.Rational(1,k)).rem(h)]
    for i in range(1,d):
        u.append(((P(x-a[i])*u[i]-c[i]*u[i-1])
                  .mul_ground(S.Rational(1,b[i]))).rem(h))
    assert ((P(x-a[d])*u[d]-c[d]*u[d-1]).rem(h)).is_zero

    def sign(g):
        g = g.rem(h)
        if g.is_zero:
            return 0
        l,r = lo,hi
        while True:
            low = high = S.Integer(0)
            for coef in g.all_coeffs():
                pr = [low*l, low*r, high*l, high*r]
                low,high = min(pr)+coef,max(pr)+coef
            if low > 0: return 1
            if high < 0: return -1
            l,r = h.refine_root(l,r,steps=8)

    z = [P(1)-v for v in u]
    assert all(sign(u[i]-u[i+1]) == 1 for i in range(d))
    def compare(i,j):
        return sign(i*i*z[j] - j*j*z[i])
    eligible = list(range(d//2+1,d+1))
    interior = eligible[:-2]
    j = interior[0]
    for i in interior[1:]:
        if compare(i,j) > 0: j=i
    e = d if compare(d,d-1) >= 0 else d-1
    print("\n",name,"|",ref,"| n,d =",sum(shells),d)
    print("theta1:", lo if lo == hi else (h.as_expr(), (lo,hi)))
    print("i : (sign(R_i-R_{d-1}), sign(R_i-R_d))",
          {i:(compare(i,d-1),compare(i,d)) for i in interior})
    if lo == hi:
        scores = {i:S.factor(i*i*z[1].eval(lo)/z[i].eval(lo)) for i in eligible}
        ratio = scores[j]/scores[e]
        print("scores:", scores, "best interior/endpoint:", ratio)
    else:
        # Exact dyadic enclosure of the best interior/endpoint ratio.
        num,den = j*j*z[e],e*e*z[j]
        left,right = 0,1
        while sign(num-right*den)>0: right*=2
        for _ in range(24):
            mid = S.Rational(left+right,2)
            if sign(num-mid*den)>=0: left=mid
            else: right=mid
        print("best interior/endpoint:",j,e,"ratio in", (left,right))
    if all(compare(j,t)>0 for t in (d-1,d)):
        print("STRICT WITNESS:", name, bs, cs, j)

for row in rows:
    inspect(*row)
```
