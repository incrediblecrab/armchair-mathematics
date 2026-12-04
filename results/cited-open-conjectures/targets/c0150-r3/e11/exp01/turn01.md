```python
from math import lcm
from sympy import Poly, QQ, cyclotomic_poly, isprime, primitive_root, symbols

x = symbols("q")
q = Poly(x, x, domain=QQ)
one = q**0
zero = one - one

# A common prime lets us compress all exact nonzero results into one product.
L = lcm(*range(3, 38))
p = L + 1
while not isprime(p):
    p += L
g = int(primitive_root(p))

checked = 0
zeros = []
product = 1
for k in range(3, 38):
    phi = Poly(cyclotomic_poly(k, x), x, domain=QQ)
    z = pow(g, (p - 1) // k, p)
    assert int(phi.eval(z)) % p == 0

    # Cutting off the first interval of i vertices gives a_i H_{j-i}.
    a = [zero]
    for i in range(1, k):
        inv = (one - q**i).invert(phi)
        a.append((((q - one)**(i - 1) * (one - q)) * inv).rem(phi))

    H = [one]
    for j in range(1, k):
        h = sum((a[i] * H[j-i] for i in range(1, j+1)), zero).rem(phi)
        H.append(h)
        checked += 1
        if h.is_zero:
            zeros.append((k, j))

        value = 0
        for c in h.all_coeffs():
            num, den = c.as_numer_denom()
            value = (value*z + int(num)*pow(int(den), -1, p)) % p
        product = product * value % p

    if k == 4:
        print("S_P2 at the primitive fourth root:",
              (H[2] * ((one-q)**2).invert(phi)).rem(phi).as_expr())

print("exact H_j checked:", checked, "zero (k,j):", zeros)
print("finite-field certificate (p, generator, product of all H_j):", p, g, product)
```
