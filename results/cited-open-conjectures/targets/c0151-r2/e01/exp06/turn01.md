```python
from collections import Counter
import sympy as sp

q, x = sp.symbols("q x", positive=True)
n = q**8
h = q/(q+1)
k = h*(n-1)
b = -(q**4+q)/(q+1)
c = q**4+q

# For a common-neighbor set of size u, the greedy recurrence is
# u_next >= b + (k-b)*u/n. Check the uniform comparison symbolically.
for label, expr in [
    ("(k-b)/n - h", (k-b)/n-h),
    ("b + (1-h)c", b+(1-h)*c),
    ("n*h - k", n*h-k),
    ("(1-1/(2q+2))^2 - h", (1-1/(2*q+2))**2-h),
]:
    print(label, "=", sp.factor(expr))

# binom(q,j)/q^j <= 1/j! <= 2^(1-j) for 1 <= j <= q.
# Thus (1+1/q)^q < 3, giving h^(2q+1) > h/9 >= 2/27.
p = sp.Poly((2*n-27*c).subs(q, x+2), x)
print("2*n-27*c at q=2+x, coefficients in ascending order:",
      list(reversed(p.all_coeffs())))
assert all(v > 0 for v in p.all_coeffs())

def check_graph(Q, modulus):
    # Vertices are field elements; distinct vertices are adjacent exactly
    # when their difference is NOT a (Q+1)-st power. Addition is XOR.
    N = Q**8
    f = [0]*N
    seen = bytearray(N)
    z = 1
    for j in range(N-1):
        assert z and not seen[z]
        seen[z] = 1
        f[z] = int(j % (Q+1) != 0)
        z <<= 1
        if z & N:
            z ^= modulus
    assert z == 1

    # Exact adjacency eigenvalues: Walsh transform of the connection indicator.
    step = 1
    while step < N:
        for i in range(0, N, 2*step):
            for t in range(i, i+step):
                a, d = f[t], f[t+step]
                f[t], f[t+step] = a+d, a-d
        step *= 2

    spectrum = Counter(f)
    K, B = max(spectrum), min(spectrum)
    assert (Q+1)*K == Q*(N-1) and (Q+1)*B == -(Q**4+Q)
    splus = sum(v*v*m for v, m in spectrum.items() if v > 0)
    u = N
    for _ in range(2*Q+1):
        assert u > 0
        u = B + ((K-B)*u + N-1)//N
    assert u > 0
    target = 2*Q+2
    print(f"q={Q}: spectrum={sorted(spectrum.items())}, s+={splus}, "
          f"u_{target-1}>={u}, omega>={target}, "
          f"squared margin>={sp.Rational(N*(target-1), target)**2-splus}")

check_graph(2, 0x11D)
check_graph(4, 0x1100B)
```
