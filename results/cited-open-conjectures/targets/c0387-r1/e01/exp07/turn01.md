```python
from math import comb
from functools import lru_cache

@lru_cache(None)
def side(r, k):
    return tuple(comb(a+r-1, r-1) * comb(3*k-a+2*r-1, 2*r-1)
                 for a in range(3*k+1))

def ehrhart(r, n, k):
    w = [v**n for v in side(r, k)]
    # Sort the three spans; their permutation multiplicities are 1, 3, or 6.
    total = w[k]**3
    for a in range(k):
        q = 3*k-a
        inner = sum(w[b]*w[q-b] for b in range(a+1, (q-1)//2+1))
        total += 3*w[a]*(w[a]*w[q-a] + 2*inner
                         + (w[q//2]**2 if q % 2 == 0 else 0))
    return total

def test(r, n):
    d = 2+3*n*(3*r-2)
    s = d+1-r
    m = s//2
    end = d if d <= 50 else m
    L = [ehrhart(r, n, k) for k in range(end+1)]
    diff = [(-1)**j*comb(d+1, j) for j in range(end+1)]
    h = [sum(diff[j]*L[k-j] for j in range(k+1)) for k in range(end+1)]
    g = []
    for i in range(m+1):
        g.append(h[i]-sum(comb(s-2*j, i-j)*g[j] for j in range(i)))
    if end == d:
        assert h[s+1:] == [0]*(d-s) and h[:s+1] == h[:s+1][::-1]
        assert all(h[i] == sum(g[j]*comb(s-2*j, i-j)
                               for j in range(min(i, s-i)+1))
                   for i in range(s+1))
    if (r, n) == (2, 1):
        print("smallest case:", "L[0:4]", L[:4], "h*", h[:s+1], "gamma", g)
    return g

cases = coeffs = zeros = 0
for r in range(2, 11):
    nmax = (320-2)//(3*(3*r-2))
    smallest = None
    for n in range(1, nmax+1):
        g = test(r, n)
        cases += 1
        coeffs += len(g)
        zeros += g.count(0)
        for i, v in enumerate(g[1:], 1):
            if v < 0:
                print("NEGATIVE: r,n,i,gamma_i =", r,n,i,v, flush=True)
                raise SystemExit
            if smallest is None or v < smallest[0]:
                smallest = (v, n, i)
    print("r", r, "n=1..", nmax, "largest index", len(g)-1,
          "minimum nonconstant (value,n,i)", smallest, flush=True)
print("complete vectors", cases, "coefficients", coeffs, "zero", zeros, "negative", 0)
```
