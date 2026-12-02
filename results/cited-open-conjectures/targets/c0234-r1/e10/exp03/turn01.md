```python
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod
import sympy as sp

x = sp.symbols("x")
X = sp.Poly(x, x, domain=sp.QQ)
one, zero = X**0, 0*X
mods = (X, X+1, X**2+X+1, X**2-X+1)
M = prod(mods, start=one)
B = M.exquo(X)
basis = []
for f in mods:
    g = M.exquo(f)
    basis.append((g*g.invert(f)).rem(M))

I = (one, zero, zero, one)

def shear(A, j, h):
    a, b, c, d = A
    v = X*h
    if j % 2:
        return a, b+v*a, c, d+v*c
    return a+v*b, b, c+v*d, d

def peel(A):
    cur, rev = A, []
    for j in range(12, 0, -1):
        a, b = cur[:2]
        high, low = (b, a) if j % 2 else (a, b)
        if high.degree() != j or low.degree() != j-1:
            return None
        h = high.LC()/low.LC()
        rev.append(h)
        cur = shear(cur, j, -h)
    assert cur == I
    word = rev[::-1]
    check = I
    for j, h in enumerate(word, 1):
        check = shear(check, j, h)
    assert check == A
    return tuple(Q(int(h.p), int(h.q)) for h in word)

def replay(h, p=None):
    red = (lambda a: a) if p is None else (lambda a: a % p)
    L, R = [0]*21, [0]*21
    vertices = []
    for j, v in enumerate(tuple(h) + tuple(-v for v in h)):
        side = j % 2
        moving, fixed = (R, L) if side else (L, R)
        moving[0] = red(moving[0] + v)
        for i in range(2, 21):
            rhs = R[0]*L[i-2] if i % 4 in (2, 3) else L[0]*R[i-2]
            moving[i] = red(rhs-fixed[i])
            if not side and i == 2:
                L[1] = L[2]
        vertices.append((side, tuple(moving)))
    assert not any(L+R)
    residuals = 0
    for j, (side, a) in enumerate(vertices):
        other, b = vertices[(j+1) % 24]
        assert other != side and vertices[j] != vertices[(j-2) % 24]
        l, r = (b, a) if side else (a, b)
        assert l[1] == l[2] and r[1] == 0
        for i in range(2, 21):
            rhs = r[0]*l[i-2] if i % 4 in (2, 3) else l[0]*r[i-2]
            assert red(l[i]+r[i]-rhs) == 0
            residuals += 1
    assert len(set(vertices)) == 24
    return len(set(vertices)), residuals

ts = sorted({Q(a,b) for a in range(-5,6) for b in range(1,4)
             if a and abs(a) != b}, key=lambda t: (abs(t.numerator)+t.denominator, t))
records = []
counts = [0]*8
for tq in ts:
    t = sp.Rational(tq.numerator, tq.denominator)
    u = 1/t-t
    for mask in range(8):
        roots = [t if not (mask >> j & 1) else -1/t for j in range(3)]
        D = sum((v*e for v, e in zip([1]+roots, basis)), zero)
        assert D.eval(0) == 1
        H = D+u*X**6
        E = (D*H-one).exquo(M)
        A = (H.compose(X**2), X*B.compose(X**2),
             X*E.compose(X**2), D.compose(X**2))
        assert A[0]*A[3]-A[1]*A[2] == one
        h = peel(A)
        if h is None:
            continue
        assert replay(h) == (24, 456)
        bad = prod(abs(v.numerator)*v.denominator for v in h)
        size = sum(abs(v.numerator).bit_length()+v.denominator.bit_length() for v in h)
        records.append((size, tq, mask, h, bad))
        counts[mask] += 1

print("t values:", len(ts), "trials:", 8*len(ts), "complete verified peelings:", len(records))
print("complete by mask 0..7:", counts)
if records:
    records.sort()
    common = 0
    for *_, bad in records:
        common = gcd(common, bad)
    print("intersection of bad-prime sets:", sorted(sp.factorint(common)))
    first = records[0]
    remaining = set(sp.factorint(first[-1]))
    cover = [first]
    while remaining:
        r = min(records, key=lambda a: (sum(a[-1] % p == 0 for p in remaining), a[0]))
        new = {p for p in remaining if r[-1] % p == 0}
        if new == remaining:
            break
        cover.append(r)
        remaining = new
    assert remaining == set(sp.factorint(common))
    for _, t, mask, h, bad in cover:
        print("cover word: t =", t, "mask =", mask, "h =", ",".join(map(str,h)))
        print("bad primes:", sorted({p for v in h for a in (abs(v.numerator),v.denominator)
                                     for p in sp.factorint(a)}))
    good17 = next((r for r in records if r[-1] % 17), None)
    if good17:
        _, t, mask, h, _ = good17
        h17 = tuple(v.numerator*pow(v.denominator,-1,17) % 17 for v in h)
        print("F17: t =", t, "mask =", mask, "h =", h17,
              "(distinct vertices, zero cyclic incidence residuals) =", replay(h17,17))
    else:
        print("17 survives the rational search.")
```
