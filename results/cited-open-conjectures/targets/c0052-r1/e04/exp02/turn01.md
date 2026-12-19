```python
from collections import defaultdict
from functools import cache, reduce
from itertools import product
from math import comb, factorial
import sympy as S

# Homogeneity determines the x exponent, so store only (y exponent, z exponent).
# Compute the forest substitution directly, also checking the initial-block formula.
cap = 16
base = [(0, 0), (1, 0), (0, 1)]
series = [[{b: 1}] for b in base]
for n in range(1, 83):
    for s, (l, r) in enumerate(((1, 2), (0, 2), (0, 1))):
        out = defaultdict(int)
        for j in range(n):
            for (a, b), v in series[l][j].items():
                for (c, d), w in series[r][n-1-j].items():
                    if a+b+c+d <= cap:
                        out[a+c, b+d] += v*w
        series[s].append(dict(out))

def initial(h):
    out = {}
    for k in range(1, 9):
        for a in range(k+1):
            b = k-a
            num = 2*h*comb(2*h-k, k-1)*comb(h+a, 2*a)*comb(h+b, 2*b)
            v, rem = divmod(num, (h+a)*(h+b))
            assert rem == 0
            if v:
                out[2*a, 2*b] = v
    return out

# Coefficients of products of chosen nonconstant substitution terms, using
# exponent shifts relative to the old monomial. Do not truncate these shifts.
@cache
def shifts(powers, n):
    if not any(powers):
        return {(0, 0): 1} if n == 0 else {}
    s = next(i for i, p in enumerate(powers) if p)
    lower = tuple(p-(i == s) for i, p in enumerate(powers))
    out = defaultdict(int)
    for j in range(1, n-sum(lower)+1):
        for (c, d), w in shifts(lower, n-j).items():
            for (a, b), v in series[s][j].items():
                out[a+c-base[s][0], b+d-base[s][1]] += v*w
    return dict(out)

suffix = (3, 1, 4, 2)
ops = {
    r: [(p, shifts(p, r)) for p in product(range(r+1), repeat=3)
        if 1 <= sum(p) <= r]
    for r in suffix
}

@cache
def row(h):
    F = initial(h)
    if 2*h <= 82:
        assert F == series[0][2*h]
    size = 2*h+1
    for r in suffix:
        out = defaultdict(int)
        for (a, b), v in F.items():
            x = size-a-b
            for (i, j, k), terms in ops[r]:
                if i > x or j > a or k > b:
                    continue
                m = v*comb(x, i)*comb(a, j)*comb(b, k)
                for (da, db), w in terms.items():
                    if a+b+da+db <= cap:
                        out[a+da, b+db] += m*w
        size += r
        F = out
    assert size-cap == 2*(h-3)+1
    C = tuple(F.get((2*j, cap-2*j), 0) for j in range(9))
    assert C == C[::-1] and C[0] > 0
    return C

def quartic(C):
    gamma = []
    for j in range(5):
        gamma.append(C[j]-sum(gamma[k]*comb(8-2*k, j-k) for k in range(j)))
    return tuple((-1)**j*v for j, v in enumerate(gamma))  # descending

samples = [quartic(row(h)) for h in range(8, 42)]
print("h=8 row, ascending:", row(8), flush=True)
print("h=8 Q, descending:", samples[0], flush=True)

# Work in u=h-8. Reconstruct 32! times each coefficient in ZZ[u].
u, s = S.symbols("u s")
U = S.Poly(u, u, domain=S.ZZ)
scale = factorial(32)
def reconstruct(values):
    dif = list(values[:33])
    basis = U**0
    out = U*0
    for k in range(33):
        out += basis.mul_ground(dif[0]*(scale//factorial(k)))
        basis *= U-k
        dif = [b-a for a, b in zip(dif, dif[1:])]
    assert out.eval(33) == scale*values[33]
    return out

raw = [reconstruct(v) for v in zip(*samples)]
g = reduce(lambda p, q: p.gcd(q), raw)
a, b, c, d, e = [p.exquo(g) for p in raw]
I = 12*a*e-3*b*d+c**2
J = 72*a*c*e+9*b*c*d-27*a*d**2-27*b**2*e-2*c**3
disc = (4*I**3-J**2).exquo_ground(27)
assert not disc.is_zero
print("coefficient degrees before/after common-factor removal:",
      [p.degree() for p in raw], [p.degree() for p in (a,b,c,d,e)], flush=True)

def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v != 0]
    return sum(i != j for i, j in zip(signs, signs[1:]))

# A zero of g, a, e, or the discriminant is an event. Descartes suffices
# when the shifted coefficients have one sign; otherwise isolate exactly.
probes = {0}
for name, f in (("common factor", g), ("leading", a), ("constant", e),
                ("discriminant", disc)):
    p = f.primitive()[1]
    at_zero = p.eval(0) == 0
    while p.eval(0) == 0:
        p = p.exquo(U)
    v = variations(p.all_coeffs())
    intervals = (p.sqf_part().intervals(inf=0, eps=S.Rational(1, 8))
                 if v else [])
    print(name, "degree", f.degree(), "sign at h=8", S.sign(f.eval(0)),
          "Descartes variations", v, "zero at h=8", at_zero,
          "positive-root isolators in u", intervals, flush=True)
    if at_zero:
        probes.add(1)
    for (lo, hi), _ in intervals:
        # Covers integer boundaries, each nonempty neighboring integer cell,
        # and the unbounded last cell, even if an isolator straddles an integer.
        probes.update(range(max(0, int(S.floor(lo))-1), int(S.ceiling(hi))+2))

def sturm_data(p):
    sf = p.sqf_part().to_field()
    seq = sf.sturm()
    return (sf.degree(),
            tuple(variations(vals) for vals in (
                [q.LC()*(-1)**q.degree() for q in seq],
                [q.eval(0) for q in seq],
                [q.LC() for q in seq])))

for z in sorted(probes):
    h = z+8
    C = row(h)
    Q = quartic(C)
    assert [p.eval(z) for p in raw] == [scale*q for q in Q]
    p = S.Poly.from_list(C[::-1], s, domain=S.ZZ)
    q = S.Poly.from_list(Q, s, domain=S.ZZ)
    degree, V = sturm_data(p)
    print("h", h, "Q (squarefree degree, V[-inf,0,+inf])", sturm_data(q),
          "row", (degree, V), flush=True)
    if V[0]-V[2] < degree:
        print("COUNTEREXAMPLE h, i, ascending row:", h, h-3, C, flush=True)
print("Completed integer-cell and boundary checks.", flush=True)
```
