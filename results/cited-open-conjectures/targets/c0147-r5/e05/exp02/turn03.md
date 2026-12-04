```python
from collections import Counter
import sympy as S

# Certify the strip products symbolically for whole parameter ranges.
# A key x represents [x][x-step][x-2*step]... down to positive indices.
z = S.Symbol("z", integer=True)

def lin(x):
    return S.expand(S.sympify(x))

def ge(x, y, lower):
    d = lin(x-y)
    slope, start = d.coeff(z), d.subs(z, lower)
    assert lin(d - slope*z - d.subs(z, 0)) == 0
    if slope >= 0 and start >= 0:
        return True
    assert slope <= 0 and start <= 0, ("crossing", x, y, lower)
    return False

def run(F, step, left, right, e, lower):
    a, b = lin(left), lin(right)
    if not ge(b, a, lower):
        a, b = b, a
    d = lin(b-a)
    assert d.coeff(z) % step == 0 and d.subs(z, 0) % step == 0
    for v, sign in ((b, e), (lin(a-step), -e)):
        if v.has(z) or v > 1:
            F[v] += sign

def singles(F, step, num, den, lower):
    for e, xs in ((1, num), (-1, den)):
        for x in xs:
            run(F, step, x, x, e, lower)

def bounds(values, lower):
    a = sorted(set(map(lin, [0, *values])), key=lambda x: x.subs(z, lower+1))
    assert all(ge(y, x, lower) for x, y in zip(a, a[1:]))
    return [(x+1, y) for x, y in zip(a, a[1:])]

def cell(i, b, wm, wn, hm, hn, k, shared):
    am = wm-b+k*(hm-i+1)
    if not shared:
        return [(1, am)]
    an = wn-b+k*(hn-i+1)
    if wm != wn and hm == hn:  # changed row, unchanged column: the psi factor
        am, an = wm-b+1+k*(hm-i), wn-b+1+k*(hn-i)
    return [(1, k*i-b+1), (1, am), (-1, an)]

def record(F, step, lhs, rhs, lower):
    for (sign, x), (s, y) in zip(lhs, rhs, strict=True):
        assert sign == s
        run(F, step, x, y, sign, lower)

def using_rows(mu, nu, k, lower):
    F = Counter()
    for lo, hi in bounds([*mu, *nu], lower):
        hm, hn = (sum(ge(w, hi, lower) for w in shape) for shape in (mu, nu))
        for i in range(1, hm+1):
            def at(b):
                return cell(i, b, mu[i-1], nu[i-1], hm, hn, k, i <= hn)
            record(F, 1, at(lo), at(hi), lower)
    return F

def using_columns(mc, nc, k, lower):
    F = Counter()
    for lo, hi in bounds([*mc, *nc], lower):
        wm, wn = (sum(ge(h, hi, lower) for h in shape) for shape in (mc, nc))
        for b in range(1, wm+1):
            def at(i):
                return cell(i, b, wm, wn, mc[b-1], nc[b-1], k, b <= wn)
            record(F, k, at(lo), at(hi), lower)
    return F

def check(label, actual, base, step, num, den, lower):
    residual = actual.copy()
    residual.subtract(base)
    singles(residual, step, den, num, lower)
    bad = {a: e for a, e in residual.items() if e}
    print(label, "unmatched factorial exponents:", bad)
    assert not bad

k = z
mu, nu0 = (k+2,k,k-1,1), (k,k,k-1,1)
A = Counter()
run(A, 1, 1, 2*k, 1, 5)
run(A, 1, 2*k+4, 3*k+1, 1, 5)
singles(A, 1, [k,3*k,4*k+2,k+3], [], 5)
RA = [
    ([], []),
    ([2*k-1,2*k+2,3*k], [k+1,k+3,3*k-1]),
    ([k-2,k,2*k-1,3*k+3], [k+1,2*k-2,2*k+4]),
    ([k,3*k-2,5*k+1], [2*k-2,3*k-1,4*k+2])
]
for r, (num, den) in enumerate(RA):
    nu = tuple(w-int(r != 0 and i == r) for i,w in enumerate(nu0))
    check(("A: all k>=5",r), using_rows(mu, nu, k, 5), A, 1, num, den, 5)

h, u = z, 3*z+1
mc = (h+3,h+2,h+1,1,1,1)
nc0 = tuple(x-1 for x in mc)
B = Counter()
for b in (1,2,3):
    run(B, 3, b, 3*h-3+b, 1, 3)
singles(B, 3, [u+1,u+2,u+5,5,4,3,u+5,u+9,u+13], [], 3)
RB = [
    ([], []),
    ([5,9,u+11], [4,8,u+13]),
    ([3,5,u+7], [4,4,u+9]),
    ([3,7,u+3], [4,8,u+5])
]
for col,(num,den) in enumerate(RB):
    nc = tuple(x+int(b == col) for b,x in enumerate(nc0,1))
    check(("B: all h>=3",col), using_columns(mc,nc,3,3), B, 3, num, den, 3)

# In B the only subtraction pairs terms with the same q-shift.
# Replace q^u by an indeterminate U; check the positive difference identity.
q, U = S.symbols("q U")
br = lambda v: (1-v)/(1-q)
b = lambda j: br(q**j)
v = lambda j: br(U*q**j)
delta = b(5)*b(9)*v(11) - b(4)*b(8)*v(13)
positive = q**4*b(9)*v(7) + q**8*b(4)*v(4)
print("B signed-pair identity residual:", S.cancel(delta-positive))
assert S.cancel(delta-positive) == 0

# In A, compare the negative product to the row-2 positive product.
# Factorwise excesses after shifting only the middle factor by q^(k-1).
K = S.symbols("K")  # q^k
excess = [
    br(K**2/q)-br(K*q) - K*q*br(K/q**2),
    br(K**2*q**2)-(K/q)*br(K*q**3) - br(K/q),
    br(K**3)-br(K**3/q) - K**3/q,
]
print("A three shifted-bracket identity residuals:", [S.cancel(x) for x in excess])
assert all(S.cancel(x) == 0 for x in excess)
```
