```python
from itertools import combinations
from math import prod
from hashlib import sha256

try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

# Laplace expansion on the first two rows: all arithmetic is integral.
cols = range(5)
splits = [(i, j, *(k for k in cols if k not in (i, j)), (-1)**(i+j+1))
          for i, j in combinations(cols, 2)]

def det5(v):
    top = {(i,j): v[i]*v[j+1] - v[j]*v[i+1] for i,j in combinations(cols, 2)}
    bot = {(i,j): v[i+3]*v[j+4] - v[j+3]*v[i+4] for i,j in combinations(cols, 2)}
    return sum(s * top[i,j] * (v[u+2]*bot[w,x] - v[w+2]*bot[u,x] + v[x+2]*bot[u,w])
               for i,j,u,w,x,s in splits)

def experiment(q, d):
    ns = [q*(d+s)-1 for s in range(9)]
    D = 5*(q*(d+4)-1)
    m = D//2
    factors = [[(h*(n+1-h), (n+1-2*h)**2) for h in range(1, n//2+1)] for n in ns]
    middle = [Z((n+1)//2 if n%2 else 1) for n in ns]
    vals = [det5([prod((A+B*z for A,B in pairs), start=u) for pairs,u in zip(factors,middle)])
            for z in range(m+1)]
    newton, fact = [], Z(1)
    for k in range(m+1):
        a, rem = divmod(vals[0], fact)
        assert not rem
        newton.append(a)
        vals = [y-x for x,y in zip(vals, vals[1:])]
        fact *= k+1
    g = [newton[-1]]
    for k in reversed(range(m)):
        g = [newton[k]-k*g[0]] + [x-k*y for x,y in zip(g,g[1:])] + [g[-1]]

    half = [Z(0)]*(m+1)
    for j, gj in enumerate(g):
        b = Z(1)
        for k in range(j, m+1):
            half[k] += gj*b
            b = b*(D-j-k)//(k+1-j)
    c = half + (half[::-1] if D%2 else half[-2::-1])
    for t in (0, 1, 2):
        direct = det5([prod((h+(n+1-h)*t for h in range(1,n+1)), start=Z(1)) for n in ns])
        hval = Z(0)
        for a in reversed(c):
            hval = hval*t+a
        assert hval == direct
    return D, c

total = increasing = positive = 0
for q in range(3, 7):
    for d in (32, 40, 48, 56, 64):
        D, c = experiment(q, d)
        m = D//2
        npos = sum(x>0 for x in c)
        inc = sum(c[k]<c[k+1] for k in range(m))
        print("q,d,D =", (q,d,D), "positive =", (npos,len(c)),
              "strict rises to middle =", (inc,m), flush=True)
        if (q,d) == (3,32):
            digest = sha256(",".join(map(str,c)).encode("ascii")).hexdigest()
            assert digest == "f6b1d8cba0ae0ad2d3618fa6e644a6d494f259da6dbda39bca3cfe9cf5ccfe83"
            print("starting target: decimal digits =", len(str(c[m])),
                  "last 24 digits =", str(c[m])[-24:], flush=True)
        for k,x in enumerate(c):
            if x < 0:
                print("WITNESS q,d,a exponent,b exponent,coefficient:", q,d,D-k,k,x, flush=True)
                raise SystemExit
        total += len(c)
        positive += npos
        increasing += inc
print("total coefficients, positive, strict lower-half rises:", total, positive, increasing)
```
