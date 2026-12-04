```python
from math import comb, isqrt

A = 32768  # Exhaust all 0 <= a < A, b = a+1, without a cap on c or m.
spf = list(range(2*A + 2))
for p in range(2, isqrt(len(spf) - 1) + 1):
    if spf[p] == p:
        for i in range(p*p, len(spf), p):
            if spf[i] == i:
                spf[i] = p

def odd_factors(z, multiplicity):
    z //= z & -z
    while z > 1:
        p = spf[z]
        e = 0
        while z % p == 0:
            z //= p
            e += multiplicity
        yield p, e

def vp(z, p):
    e = 0
    while z % p == 0:
        z //= p
        e += 1
    return e

def vfac(z, p):
    e = 0
    while z:
        z //= p
        e += z
    return e

primes = [p for p in range(2, 128) if spf[p] == p]
square63 = {i*i % 63 for i in range(63)}
counts = [0]*5
first_miss = None
max_n = 0
hits = []
print("Counts: parity-admissible divisors, eligible square candidates, "
      "survive p=2, survive p<=7, survive p<=127", flush=True)

for a in range(A):
    b = a + 1
    s = 2*b
    s2 = s*s
    M = 2*s2*(s2-1)
    ds = [1]
    # The odd parts of s, s-1, s+1 are pairwise coprime.
    for z, mult in ((s, 2), (s-1, 1), (s+1, 1)):
        for p, e in odd_factors(z, mult):
            old = ds
            ds = old.copy()
            power = 1
            for _ in range(e):
                power *= p
                ds.extend([v*power for v in old])
    # t^2=3s^2+1+d is odd square, and M/d must be even.
    for h in range(2 if s % 4 else 3, 1 + 2*vp(s, 2)):
        counts[0] += len(ds)
        for v in ds:
            d = v << h
            T = 3*s2 + 1 + d
            if T % 63 not in square63:
                continue
            t = isqrt(T)
            if t*t != T or (t-(2*a+1)) % 4:
                continue
            c = (t-1)//2
            n = s2-1 + M//d
            m = n//2
            if n <= 8192 or not b < c <= m:
                continue
            counts[1] += 1
            max_n = max(max_n, n)
            U = s
            V = (c-b)*(c+b+1)
            assert n == 2*m+1
            assert (2*b+1)*(m-a)*V == (2*a+1)*(m+a+2)*(U+V)

            # R=(E_c/E_a)/(U/V); a nonzero valuation proves R != 1.
            for p in primes:
                e = (vp(t*V, p) - vp((2*a+1)*U, p)
                     + vfac(m-a, p) - vfac(m-c, p)
                     + vfac(m+a+1, p) - vfac(m+c+1, p))
                if e:
                    witness = (n, a, b, c, p, e)
                    if first_miss is None or witness < first_miss:
                        first_miss = witness
                    break
                if p == 2:
                    counts[2] += 1
                elif p == 7:
                    counts[3] += 1
            else:
                counts[4] += 1
                gap = c-a
                if t*V*comb(m-a, gap) == (2*a+1)*U*comb(m+c+1, gap):
                    # Odd centered moments of F, divided by
                    # 2*n*(-1)^(m-a)*E_a/V. Even centered moments are zero.
                    moments = [sum(w*(2*u+1)**(j-1)
                                   for u, w in ((a,V), (b,-U-V), (c,U)))
                               for j in (1, 3, 5)]
                    assert moments[:2] == [0, 0] and moments[2] != 0
                    hits.append((n, a, b, c, V, moments))
                    print("HIT (n,a,b,c,V,scaled moments 1,3,5):", hits[-1], flush=True)
    if a+1 in (256, 1024, 4096, 16384, A):
        print("a <", a+1, "cumulative counts", counts, "max candidate n", max_n, flush=True)

print("Smallest rejected candidate (n,a,b,c,witness prime,v_p(R)):", first_miss)
print("Exact hits:", hits)
print("For a >= A the divisor identity forces n >", (2*A+2)**2-1)
```
