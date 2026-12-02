```python
from sympy import Poly, QQ, ZZ, Rational, sign, symbols
from sympy.functions.combinatorial.numbers import stirling

x, z = symbols("x z")
zero = Poly(0, x, domain=ZZ)
one = Poly(1, x, domain=ZZ)
X = Poly(x, x, domain=ZZ)
D, H = {1: one}, {1: one}

for b in range(2, 11):
    c = lambda k: stirling(b, k, kind=1, signed=False)
    D[b] = sum((c(k) * sum((X**i for i in range(1, b-k)), zero) * D[k]
                for k in range(1, b-1)), zero)
    H[b] = sum((c(k) * D[k] for k in range(1, b+1)), zero)

    # Independent check: sum the reduced dual kernel over k-block flats.
    # A j-block intermediate flat has S(j,k) coarsenings with k blocks.
    direct = zero
    for k in range(1, b):
        rev_chi = sum(((-1)**(b-j) * c(j) * stirling(j, k, kind=2) * X**(b-j)
                       for j in range(k, b+1)), zero)
        direct += ((-1)**(b-k) * rev_chi).exquo(X-one) * H[k]
    assert H[b] == direct

    if b not in (9, 10):
        continue
    d = b-2
    rem, gamma = H[b], []
    for i in range(d//2+1):
        a = rem.nth(i)
        gamma.append(a)
        rem -= a * X**i * (one+X)**(d-2*i)
    assert rem.is_zero
    G = Poly.from_list(gamma[::-1], z, domain=QQ)
    gcd = G.gcd(G.diff())
    Q = G.exquo(gcd)
    seq = Q.sturm()
    left = [int(sign(p.LC())) * (-1)**p.degree() for p in seq]
    right = [int(sign(p.eval(0))) for p in seq]
    def variations(s):
        s = [a for a in s if a]
        return sum(a != b for a, b in zip(s, s[1:]))
    print("K", b, "H (ascending):", H[b].all_coeffs()[::-1])
    print("G (ascending):", gamma, "gcd:", gcd.as_expr())
    print("Sturm signs at -infinity and 0:", left, right,
          "negative roots:", variations(left)-variations(right), "degree:", Q.degree())
    print("G signs:", [(str(t), int(sign(G.eval(t)))) for t in
                       (-10, -1, Rational(-1, 4), Rational(-1, 10), Rational(-1, 20), 0)])
```
