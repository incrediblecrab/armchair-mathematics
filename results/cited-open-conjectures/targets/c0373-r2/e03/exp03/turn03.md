```python
from pathlib import Path
from math import factorial, isqrt, prod
from hashlib import sha256
from sympy import isprime

S = 10**12
sites = (129, 130)
gap_floors = [
    (49711951151, 47024695933), (93973335964, 88919259865),
    (175833281502, 166754369558), (317709908648, 302793070103),
    (532430523663, 511934522925), (780631560010, 761038520200),
    (951805474547, 942810270065), (997677670122, 996729328194),
]
# T_j = (L^{j+2} P)_k / (L^j P)_k^4 = gap_{j+1}^2 gap_{j+2}.
# Even if the previous run's files do not persist, its exact floors enclose T_j.
bounds = {}
for j in range(7):
    for i, k in enumerate(sites):
        g, h = gap_floors[j][i], gap_floors[j+1][i]
        bounds[j, k] = (g*g*h // S**2,
                        ((g+1)**2*(h+1) + S**2-1) // S**2)

work = Path("/tmp/gessel4128-x71ztf58")
f = work / "residues"
if f.is_file():
    X, Q, primes = [0]*18, 1, set()
    for line in f.read_text().splitlines():
        p, *r = map(int, line.split())
        assert len(r) == 18 and p not in primes and isprime(p)
        primes.add(p)
        u = pow(Q, -1, p)
        X = [x + Q*((y-x)*u % p) for x, y in zip(X, r)]
        Q *= p
    assert Q > factorial(4128) > sum(X) and min(X) > 0
    assert sha256(b"".join(x.to_bytes(5455, "big") for x in X)).hexdigest() == \
        "fdb584c3390b4439a4cbacae347c0e9314bda4c5ce96ef9f667119a833b5f494"
    rows = [X]
    for depth in range(1, 9):
        a = rows[-1]
        b = [v*v-u*w for u,v,w in zip(a,a[1:],a[2:])]
        assert min(b) > 0
        rows.append(b)
        if depth >= 2:
            j = depth-2
            for k in sites:
                numerator = S*b[k-121-depth]
                denominator = rows[j][k-121-j]**4
                lo, rem = divmod(numerator, denominator)
                hi = lo + bool(rem)
                oldlo, oldhi = bounds[j, k]
                assert oldlo <= lo <= hi <= oldhi
                bounds[j, k] = lo, hi
    print("Direct CRT five-entry comparison verified.")
    for name in ("residues", "run.py", "g", "g.cpp"):
        (work/name).unlink()
    if not any(work.iterdir()):
        work.rmdir()

for j in range(7):
    print("j =", j, "bounds on 10^12 * T_j at 129,130:", [bounds[j,k] for k in sites])
assert min(lo for lo,hi in bounds.values()) > 0
print("Upper bounds on 10^12 * q after depth 5:",
      [S-x for x in gap_floors[5]])
assert all(4*(S-x) < S for x in gap_floors[5])

p = 3
m = 2**p
n = m**6 + m**3//2
d = 2*p+4
band = [k for k in range(isqrt(4*n), isqrt(4*n)+m+2)
        if 8*k-m >= 0 and (8*k-m)**2 >= 256*n
        and (8*k-5*m < 0 or (8*k-5*m)**2 <= 256*n)]
K = max(band)+d
M = 1 << (2*(n+K+1)-1).bit_length()
primes = [z for z in range(1+M, 2**30, M) if isprime(z)]
print("Next case (not tested): n, band, depth, transform length:",
      n, band, d, M)
print("30-bit NTT primes compatible with this length:", len(primes),
      "bits in their product:", prod(primes).bit_length(),
      "bits in n!:", factorial(n).bit_length())
```
