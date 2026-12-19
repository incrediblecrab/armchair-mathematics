```python
from math import comb, factorial, isqrt

def U(n, h):
    # Start with a=0 and update the signed summand by its exact ratio.
    term = (-1)**h * comb(2*n - 1, h)
    total = term
    for a in range(h):
        v = n - a
        i = h - a
        term, rem = divmod(-term * v*v * i * (2*v - 1 - i),
                           (a + 1) * (2*v - 1) * (2*v - 2))
        assert rem == 0
        total += term
    return total

def direct(n, h):
    return sum((-1)**(h-a) * comb(n, a)**2 * factorial(a)
               * comb(2*(n-a)-1, h-a) for a in range(h+1))

H = 10**40
L = 3*H + isqrt(8*H*H)  # L/H < 3+2*sqrt(2) < (L+1)/H
X, Y = 1, 1
print("m n k r sign(D) floor(10^12 G) floor(10^12 b_k) "
      "floor(10^8 n*(G-3-2sqrt(2))), where G=nD/U_r^2")
for m in range(1, 7):
    X, Y = 3*X + 4*Y, 2*X + 3*Y
    if m < 3:
        continue
    k, r = (X-1)//2, (Y-1)//2
    n = k+r
    assert k*(k+1) == 2*r*(r+1) and n < 2*k
    hs = (r-1, r, r+1)
    A, B, C = (U(n, h) for h in hs)
    if m == 3:
        assert (A, B, C) == tuple(direct(n, h) for h in hs)
    assert min(A, B, C) > 0
    q = B*B
    D = q - A*C
    p = n*D
    den = comb(n, r)**2 * factorial(r)
    lo, hi = (10**8*n*(p*H-q*t)//(q*H) for t in (L+1, L))
    assert lo == hi
    print(m, n, k, r, (D > 0)-(D < 0), 10**12*p//q, 10**12*B//den, lo,
          flush=True)
    if m == 3:
        print("Exact D at m=3:", D, flush=True)
```
