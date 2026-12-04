```python
from math import comb, factorial, log1p, sqrt

def U(n, j):
    if not 1 <= j <= n:
        return 0
    # Expand the coefficient defining U_{n-j} in (3.13).
    term = comb(n, j)**2 * factorial(n-j)
    total = term
    for i in range(n-j):
        l = j+i
        term = term * (n-l) * (2*l) * (2*l+1) // (
            (i+1) * (2*l-i) * (l+1)**2
        )
        total += -term if i % 2 == 0 else term
    return total

def V(n, j):
    h = j+1
    if 2*h > n:
        return 0
    # Group ordered pairs (a,b) by s=a+b. Edge is the a=h term;
    # layer is the sum over h <= a <= s-h.
    edge = (comb(n,h)*comb(n-h,h))**2 * factorial(n-2*h)
    layer = total = edge
    for s in range(2*h+1, n+1):
        edge = edge * (n-s+1) // (s-h)**2
        layer = ((4*s-2)*(n-s+1)*layer
                 + 2*h*h*(3*s-2*h)*edge) // s**3
        total += layer
    return total

def direct_V(n, j):
    f = [factorial(i) for i in range(n+1)]
    return sum(f[n]**2 // ((f[a]*f[b])**2*f[n-a-b])
               for a in range(j+1, n-j)
               for b in range(j+1, n-a+1))

scale = 10**8
print("m n k sign; exact floor/ceil of 10^8*(P_k^2/(P_- P_+)-1); "
      "approx sqrt(n)*C interval", flush=True)
for m in range(1, 25):
    n, k = 15*m*m+1, 15*m+1
    js = (k-1, k, k+1)
    upper = [U(n,j) for j in js]
    errors = [V(n,j) for j in js]
    if m <= 3:
        assert errors == [direct_V(n,j) for j in js]
    lower = [max(0,u-v) for u,v in zip(upper,errors)]
    if m <= 2:
        assert lower == upper
        print("exact triple", m, upper, "D =", upper[1]**2-upper[0]*upper[2])
    if k == n:
        continue
    den_lo, den_hi = upper[0]*upper[2], lower[0]*lower[2]
    d_lo = lower[1]**2 - den_lo
    d_hi = upper[1]**2 - den_hi
    sign = "positive" if d_lo > 0 else "negative" if d_hi < 0 else "unresolved"
    if den_hi == 0:
        print(m, n, k, sign, "upper ratio unbounded", flush=True)
        continue
    print(m, n, k, sign,
          (scale*d_lo//den_lo, -((-scale*d_hi)//den_hi)),
          (round(sqrt(n)*log1p(d_lo/den_lo), 9),
           round(sqrt(n)*log1p(d_hi/den_hi), 9)), flush=True)
```
