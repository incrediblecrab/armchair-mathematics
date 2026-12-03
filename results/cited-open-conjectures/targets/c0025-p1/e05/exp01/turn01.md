```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod

# R = F2[t]/P, V = R^2. The representative is g(u,v) = (v,u+t*v).
# B is the coefficient of t^(m-1) in u*v' + v*u'.
def test_class(m, P):
    q = 1 << m
    mask = q - 1
    xt = [(a << 1) ^ (P if a & (q >> 1) else 0) for a in range(q)]
    mul = []
    for a in range(q):
        row = [0]
        for _ in range(m):
            row += [v ^ a for v in row]
            a = xt[a]
        mul.append(row)

    def g(x):
        a, b = x & mask, x >> m
        return b | ((a ^ xt[b]) << m)

    def B(x, y):
        return (mul[x & mask][y >> m] ^ mul[x >> m][y & mask]) >> (m - 1)

    def ker(op):
        pivots, basis = {}, []
        for i in range(2 * m):
            v = 1 << i
            w = op(v)
            while w:
                k = w.bit_length() - 1
                if k not in pivots:
                    pivots[k] = w, v
                    break
                z, u = pivots[k]
                w, v = w ^ z, v ^ u
            else:
                basis.append(v)
        return basis

    def quadratic_nonzero(basis, op):
        return (any(B(v, op(v)) for v in basis) or
                any(B(v ^ w, op(v ^ w)) for v, w in combinations(basis, 2)))

    N = lambda x: g(x) ^ x
    K = ker(N)
    assert not K  # P(0)=1 and g+g^(-1) acts as multiplication by t.
    fixes = (any(B(v, w) for v, w in combinations(K, 2)) or
             quadratic_nonzero(ker(lambda v: N(N(v))), N) or
             quadratic_nonzero(ker(lambda v: g(g(v)) ^ g(v) ^ v), g))

    # Independent prediction: f=X^2+X+1 supplies a plane exactly when
    # t+1 has multiplicity one in P. Test P(1) and P'(1) in F2.
    odd_degrees = sum(1 << i for i in range(1, m + 1, 2))
    assert fixes == (P.bit_count() % 2 == 0 and
                     (P & odd_degrees).bit_count() % 2 == 1)
    if fixes:
        return None

    # A commuting map commutes with t=g+g^(-1), hence is R-linear.
    # Its columns must be (a,b), g(a,b). It preserves B iff det_R=1.
    sq = [mul[a][a] for a in range(q)]
    return sum((sq[a] ^ sq[b] ^ xt[mul[a][b]]) == 1
               for a in range(q) for b in range(q))

target = Fraction(89, 325)
for m in (5, 6, 7, 8):
    order = 2**(m*m) * prod(4**i - 1 for i in range(1, m + 1))
    missing = {}
    # Distinct P give distinct characteristic polynomials X^m P(X+X^(-1)).
    for P in range((1 << m) + 1, 1 << (m + 1), 2):
        c = test_class(m, P)
        if c is not None:
            assert c > 0 and order % c == 0
            missing[P] = c
    hist = Counter(missing.values())
    subtotal = sum((Fraction(n, c) for c, n in hist.items()), Fraction())
    assert subtotal > target
    print(f"m={m}: {len(missing)} certified classes; subtotal={subtotal}; "
          f"gap={subtotal-target}; subtotal decimal={float(subtotal):.8f}")
    print("  centralizer order : class count =", sorted(hist.items()))
    print("  P bitmasks (hex, bit i is coefficient of t^i) =",
          " ".join(f"{P:x}" for P in missing))
```
