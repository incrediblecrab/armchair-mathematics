```python
from fractions import Fraction
from math import factorial, prod
import numpy as np

def alpha(k):
    return 2**k * prod(range(1, 2*k, 2))

def zeros(n):
    return np.zeros(n, dtype=object)

def add_product(out, left, right):
    v = np.convolve(left, right)
    out[:len(v)] += v

# Set hbar^2 = 12q, t_k = alpha(k)*s_k, G_k = alpha(k)*R_k.
# Store q-coefficients; at (k,a,b,h) the omitted x-power is k+6a+9b-3h.
U, G, Gx, S = {}, {}, {}, {}
for a in range(8):
    for b in range(12 if a <= 4 else 10):
        w = 6*a + 9*b
        splits = [(i, j, a-i, b-j) for i in range(a+1) for j in range(b+1)]
        u = zeros((w+1)//3 + 1)
        if a == b == 0:
            u[0] = 1  # u=x
        if a:
            u += G[7, a-1, b]
        if b:
            u += G[10, a, b-1]
        U[a,b] = u
        S[0,a,b] = zeros(w//3 + 1)
        S[0,a,b][0] = int(a == b == 0)

        def inner_square(F, k):
            out = zeros((w+k)//3 + 1)
            for i in range(1, k//2 + 1):
                part = zeros(len(out))
                for l,m,r,s in splits:
                    add_product(part, F[i,l,m], F[k-i,r,s])
                out += part if 2*i == k else 2*part
            return out

        for k in range(1, 11):
            # For G(z)=sum G_k z^k and S=G(z)^2, the resolvent identity is
            # S = 1 + 4zuS + 6qz S_xx - 18qz (G_x)^2.
            inner = inner_square(G, k)  # S_k - 2G_k
            assert not any(inner % 2)
            us = zeros(len(inner))
            for l,m,r,s in splits:
                add_product(us, U[l,m], S[k-1,r,s])
            prev = S[k-1,a,b]
            d = w+k-1 - 3*np.arange(len(prev), dtype=object)
            shift = 3*d*(d-1)*prev - 9*inner_square(Gx, k-1)
            v = 2*us - inner//2
            n = min(len(v)-1, len(shift))
            v[1:1+n] += shift[:n]
            assert not any(shift[n:])
            G[k,a,b] = v
            Gx[k,a,b] = (w+k - 3*np.arange(len(v), dtype=object))*v
            S[k,a,b] = 2*v + inner

        if a:
            # Independent KdV flow: partial_{s7} u = partial_x G_8 / 30.
            flow = Gx[8,a-1,b]
            assert np.array_equal(30*a*u, flow[:len(u)]) and not any(flow[len(u):])

def extract(a, b):
    g = 1 + 2*a + 3*b
    # Every x-power in u is 1 mod 3. At x=0 only q*u_x^2/2 and
    # q^2*u_xxxx survive. The needed x^1 and x^4 coefficients are adjacent.
    square = sum(U[i,j][-1] * U[a-i,b-j][-1]
                 for i in range(a+1) for j in range(b+1))
    fourth = 24 * U[a,b][-2]
    J = Fraction(int(square + 2*fourth) * factorial(a) * factorial(b),
                 2 * 12**g * alpha(7)**a * alpha(10)**b)
    m = 2*g - 2 + a + b
    return J, J/(m*(m+1))

for a,b,g in [(1,0,3), (0,1,4)]:
    assert extract(a,b)[1] == Fraction(1, 24**g * factorial(g))

def v7(n):
    assert n
    e = 0
    while n % 7 == 0:
        n //= 7
        e += 1
    return e

for a,b in [(7,9), (4,11)]:
    J,I = extract(a,b)
    print("tuple", (a,b))
    for label, f in [("J",J), ("I",I)]:
        v = v7(f.numerator) - v7(f.denominator)
        unit = f / Fraction(7)**v
        print(label, f)
        print("valuation", v, "unit mod 49",
              (unit.numerator * pow(unit.denominator, -1, 49)) % 49)
```
