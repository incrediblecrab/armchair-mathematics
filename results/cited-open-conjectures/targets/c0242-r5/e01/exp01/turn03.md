```python
from math import comb, isqrt

Q = 2**61 - 1
primes = params = profiles = modular_hits = top_hits = both_hits = minors = 0

def gaps(row, r):
    g = [(-v if (r+a) % 2 else v) for a, v in enumerate(row[:len(row)//2+1])]
    return [x-y for x, y in zip(g, g[1:])] + [2*g[-1]]

def check(top, mid, m):
    # Every integer top cancellation survives mod Q. Keep all colliding pairs.
    z = [v % Q for v in top]
    left = {}
    screened = exact = both = 0
    for c in range(5, m//2):
        b = c-1
        for a in range(3, b):
            left.setdefault((z[a]+z[b]) % Q, []).append((a,b))
        for d in range(c+1, m//2+1):
            for a,b in left.get((-z[c]-z[d]) % Q, ()):
                screened += 1
                if top[a]+top[b]+top[c]+top[d] == 0:
                    exact += 1
                    if mid[a]+mid[b]+mid[c]+mid[d] == 0:
                        both += 1
                        yield (a,b,c,d)
    yield screened, exact, both

for u in range(273, 667):
    p = 30*u+1
    if any(p % d == 0 for d in range(2, isqrt(p)+1)):
        continue
    periods = [m for m in range(13, u+1, 2) if u % m == 0]
    if not periods:
        continue
    primes += 1
    n, h = p+3, (p+3)//2
    r = h-1
    row = [0]*u
    w = 1
    for j in range(2*r+1):
        row[(j-r) % u] += w
        w = -w*(2*r-j)//(j+1)
    for m in periods:
        mid = [sum(row[a::m]) for a in range(m)]
        top = [mid[a-1]-2*mid[a]+mid[(a+1) % m] for a in range(m)]
        for result in check(top, mid, m):
            if len(result) == 4:
                support = {s*a % m for a in result for s in (-1,1)}
                moments = [0]*5
                w = 1
                for k in range(n+1):
                    if (k-h) % m in support:
                        for j in range(5):
                            moments[j] += w*k**j
                    w = -w*(n-k)//(k+1)
                print("WITNESS n,m,t,radii:", n,m,u//m,result,
                      "moments[0:4]:", moments[:4], "moment[4] nonzero:", moments[4] != 0,
                      flush=True)
            else:
                q, first, both = result
                modular_hits += q
                top_hits += first
                both_hits += both
        x, y = gaps(mid,r), gaps(top,r+1)
        assert min(x) > 0 and min(y) > 0
        assert all(x[i]*y[i+1] > x[i+1]*y[i] for i in range(len(x)-1))
        minors += len(x)-1
        profiles += comb(m//2-2,4)
        params += 1

print("8192 < n <= 20000: prime sizes, parameter pairs, radius quadruples:",
      primes, params, profiles)
print("Top cancellations mod Q, top cancellations over Z, joint cancellations over Z:",
      modular_hits, top_hits, both_hits)
print("Strictly positive adjacent gap determinants:", minors)
```
