```python
from collections import Counter
from ctypes.util import find_library
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial, lcm, prod
from shutil import which
from time import monotonic

# Independent exact DVV evaluator for the proposed attaining tuples.
# U = 24^g g! prod_i (2d_i+1)!! times the integral.
df = [1]
for d in range(1, 142):
    df.append((2*d + 1) * df[-1])

@cache
def U(ds):
    n = len(ds)
    t = sum(ds) - n + 3
    assert n and t >= 0 and t % 3 == 0
    g = t // 3
    if g == 0:
        return factorial(n-3) * prod(df[d] for d in ds) // prod(factorial(d) for d in ds)
    if n == 1:
        return df[ds[0]]
    d, rest = ds[0], ds[1:]
    if d == 1:
        return 3 * (2*g-2+len(rest)) * U(rest)
    ans = 0
    for j, m in Counter(rest).items():
        if d+j == 0:
            continue
        a = list(rest)
        a.remove(j)
        ans += m*(2*j+1)*U(tuple(sorted(a+[d+j-1])))
    if d < 2:
        return ans
    for r in range(d-1):
        s = d-2-r
        ans += 12*g*U(tuple(sorted((r,s)+rest)))

    # Pin one labeled mark to the right: this accounts for the DVV factor 1/2.
    groups = tuple(Counter(rest[:-1]).items())
    for ks in product(*(range(m+1) for _,m in groups)):
        left = tuple(x for (x,m),k in zip(groups,ks) for _ in range(k))
        right = tuple(x for (x,m),k in zip(groups,ks) for _ in range(m-k)) + rest[-1:]
        ways = prod(comb(m,k) for (_,m),k in zip(groups,ks))
        w = sum(left)-len(left)+2
        for r in range((-w) % 3, d-1, 3):
            h = (w+r)//3
            if 0 <= h <= g:
                s = d-2-r
                ans += (ways * comb(g,h) * U(tuple(sorted((r,)+left)))
                        * U(tuple(sorted((s,)+right))))
    return ans

def integral(ds):
    ds = tuple(sorted(ds))
    g = (sum(ds)-len(ds)+3)//3
    return Fraction(U(ds), 24**g * factorial(g) * prod(df[d] for d in ds))

def vp(x,p):
    assert x
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e

g = 24
primes = [p for p in range(5,50) if all(p % q for q in range(2,int(p**0.5)+1))]
B = prod(p**(48//(p-1)) for p in primes)
counts = [1]+[0]*69
for j in range(1,70):
    for i in range(j,70):
        counts[i] += counts[i-j]
print("partitions:",counts[69],"B:",B,flush=True)
start = monotonic()
L = 1
for p in primes:
    d = (p-1)//2
    k = g//d
    last = 3*g-2-k*(d-1)
    I = integral((d,)*k+(last,))
    den = I.denominator
    e = vp(den,p)
    unit = I.numerator * pow(den//p**e,-1,p) % p
    stripped = den // (2**vp(den,2)*3**vp(den,3))
    L = lcm(L,stripped)
    print(f"p={p} tuple=({d}^{k},{last}) exponent={e} p^e*I mod p={unit}"
          f" stripped_den_divides_B={B%stripped==0}",flush=True)
    if p in (5,7) or B % stripped:
        print("  reduced integral:",I,flush=True)
print("witness LCM:",L,"equals B:",L==B,
      "states:",U.cache_info().currsize,"seconds:",round(monotonic()-start,2))
print("native backends for exhaustive scan:",
      {c:which(c) for c in ("c++","g++","clang++")}, "gmp:",find_library("gmp"))
```
