```python
from math import isqrt, prod
from fractions import Fraction

def primes_to(n):
    sieve = bytearray(b"\1") * (n + 1)
    sieve[:2] = b"\0\0"
    for d in range(2, isqrt(n) + 1):
        if sieve[d]:
            sieve[d*d::d] = bytes((n - d*d)//d + 1)
    return [i for i in range(n + 1) if sieve[i]]

# Independently verify the previous minimum using reduced forms and direct
# lattice enumeration, without factoring residuals or using Gauss's formula.
t = 20_019_022
h = 0
for k in range(isqrt(t//3) + 1):
    v = t + k*k
    for A in range(max(1, 2*k), isqrt(v) + 1):
        if v % A == 0:
            # [A, +/-2k, v/A]; -4t is fundamental, so all are primitive.
            h += 1 if k == 0 or A == 2*k or A*A == v else 2
squares = {i*i for i in range(isqrt(t) + 1)}
rf = 0
for w in range(isqrt(t)//5 + 1):
    v = t - 25*w*w
    for u in range(isqrt(v//2) + 1):
        vv = v - u*u
        if vv in squares:
            rf += (1 if w == 0 else 2)*(1 if u == 0 else 2)*(1 if vv == 0 else 2)*(1 if u*u == vv else 2)
assert (h, rf) == (1620, 3824)
print("Independent counts at Y=29:", h, rf, rf//16, 1-Fraction(5*rf, 12*h), flush=True)

qs = [q for q in primes_to(97) if q >= 11]
sq = {q: {i*i % q for i in range(1, q)} for q in qs}
a = {}
for q in qs:
    # Each affine fiber has 1+Legendre(discriminant,q) points.
    ds = [((x+1)**2 + 4*(x**3+x*x-3*x+1)) % q for x in range(q)]
    a[q] = -sum(0 if d == 0 else 1 if d in sq[q] else -1 for d in ds)
print("New (q,a_q):", [(q,a[q]) for q in qs if q > 73], flush=True)

B = 65_536
blocks = 512
trial = primes_to(isqrt(10_000_001 + 840*(blocks*B + 2)) + 1)

def prime(p):
    for d in trial:
        if d*d > p:
            return True
        if p % d == 0:
            return False
    return True  # trial contains every prime through sqrt(search ceiling)

def solve(Y):
    sel = [q for q in qs if q <= Y]
    m = prod(q for q in sel if a[q] == 2)
    lo = 10_000_002
    p0 = lo + (71*pow(m, -1, 840) - lo) % 840
    bad = []
    proxy = Fraction(1)
    for q in sel:
        e = 1 if a[q] >= 3 else 0 if a[q] == 2 else -1
        def F(v):
            return Fraction((q-v)**2, q*(q-a[q]*v+v*v))
        assert F(e) == max(map(F, (-1, 0, 1)))
        proxy *= F(e)
        if e:
            rejects = []
            for k in range(q):
                v = -8*m*(p0 + 840*k) % q
                if (0 if v == 0 else 1 if v in sq[q] else -1) != e:
                    rejects.append(k)
            bad.append((q, rejects))

    # Process ALL indices in order. A strided slice deletes exactly one
    # rejected residue class, so the first surviving prime is the least.
    for block in range(blocks):
        start = block*B
        alive = bytearray(b"\1") * B
        for q, rejects in bad:
            for k in rejects:
                j = (k-start) % q
                alive[j::q] = bytes((B-1-j)//q + 1)
        j = alive.find(1)
        while j != -1:
            p = p0 + 840*(start+j)
            if prime(p):
                s = m*p
                assert s % 840 == 71
                for q in sel:
                    v = -8*s % q
                    assert (0 if not v else 1 if v in sq[q] else -1) == (
                        1 if a[q] >= 3 else 0 if a[q] == 2 else -1)
                print("Y,m,least_p,t,n,isqrt(t),exact_proxy:",
                      Y,m,p,2*s,(s-1)//10,isqrt(2*s),proxy, flush=True)
                return
            j = alive.find(1, j+1)
    print("Y,exhausted through p:", Y,p0+840*(blocks*B-1), flush=True)

for Y in (79, 83, 89, 97):
    solve(Y)
```
