```python
from math import comb
from fractions import Fraction
import sympy as s

N, k = s.symbols("N k")
cassini = (N-k)*(N-k-1) - (N+1)*(k+2)
shifted = (N+3)*(k+3) - (N-k+1)*(N-k)
assert s.expand(shifted + cassini) == 4*k - N + 7

fib = [0, 1]
for _ in range(24):
    fib.append(sum(fib[-2:]))

for i in (2, 3, 5, 6):
    U, V, W = fib[2*i+1:2*i+4]
    N, k = V*W-1, U*V-2
    n = N+2
    assert U*W == V*V+1 and N % 2 == 1 and 2*(k+2) < N

    def G(j):
        a = min(j, n-j)
        return int(a == k+2 or (a <= k+1 and (a-k-1) % 2 == 0))

    B = comb(N, k)
    B1 = B*(N-k)//(k+1)
    B2 = B1*(N-k-1)//(k+2)
    assert B+B1 == B2

    def R(j):
        return Fraction((N+1)*(N+2), (j+1)*(N-j+1))-2

    D = B*(R(k)-R(k+2)) + B1*(R(k+1)-R(k+2))
    factor = Fraction(4*k-N+7, (k+2)*(k+3))
    assert 4*k-N+7 == V*(3*U-V) > k+2
    assert D == comb(N+2, k+1)*factor and D.denominator == 1
    D = int(D)
    E = G(1) - (-1)**k*D

    if i != 6:
        # Independent check on the full seed: Lemma 3.1 and endpoint interpolation.
        moments = [0]*4
        direct_E = 0
        c, prev = 1, 0
        for j in range(n+1):
            if G(j):
                sign = (-1)**(j % 2)
                term = sign*c
                for h in range(4):
                    moments[h] += term
                    term *= j
                direct_E -= sign*(c+prev)  # n odd; c+prev = C(n+1,j)
            prev, c = c, c*(n-j)//(j+1)
        assert moments[:3] == [0, 0, 0] and moments[3] != 0
        assert direct_E == E
        print("full-grid check:", "i =", i, "degree =", n-3,
              "m3 =", moments[3] if i == 2 else f"nonzero ({abs(moments[3]).bit_length()} bits)")
    assert E not in (0, 1) and 1-E not in (0, 1)
    print("i, seed n, k, D/C(n,k+1), sign(E), bits(|E|):",
          i, n, k, factor, (E > 0)-(E < 0), abs(E).bit_length())
    if i == 2:
        print("exact E, complement E:", E, 1-E)

phi = (1+s.sqrt(5))/2
a = phi**-2
limit = (4*a-1)/(a**3*(1-a))
assert s.simplify(limit - s.sqrt(5)*phi**4) == 0
print("exact limit N*D/C(N,k):", s.expand(s.sqrt(5)*phi**4))
```
