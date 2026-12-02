```python
import math
import time
from collections import Counter
import sympy as s

x = s.symbols("x")
def P(f):
    return s.Poly(f, x, domain=s.ZZ)

# S_n(F) is the sum of the nth powers of the roots of monic F.
# If alpha=beta^r in Q(alpha), then S_(r*j)(H)-S_j(H) is divisible
# by r^2: apply the integer-matrix trace congruence at r^2 and r
# to multiplication by beta^j. Test obstructions uniform in p.
def sums(f, limit):
    d = f.degree()
    lower = [(d-i, int(c)) for (i,), c in f.terms() if i < d]
    a = [0]*(limit+1)
    for n in range(1, limit+1):
        a[n] = -sum(c*(n if j == n else a[n-j])
                    for j, c in lower if j <= n)
    return a

phi3 = P(x**2+x+1)
phi12 = P(x**4-x**2+1)
counts = Counter()
for p in s.primerange(7, 2001):
    k = (p+1)//2
    N = s.Poly.from_dict({(0,):1, (1,):1, (k,):-1, (p,):1, (p+1,):1},
                         x, domain=s.ZZ)
    extra = p%24 in (5,19)
    C = phi3*phi12 if extra else phi3
    if p <= 103:
        S = sums(N.exquo(C), 2*p)
    else:
        S = [u-v for u,v in zip(sums(N, 2*p), sums(C, 2*p))]
    j2 = 3 if extra else 1
    jp = 1 if p%4 == 3 else 2
    diffs = (S[2*j2]-S[j2], S[3]-S[1], S[p*jp]-S[jp])
    expected = (6 if extra else 2, -3,
                -2*p if jp == 1 else -(p*(p-5)*(p-7))//12)
    assert diffs == expected and all(v % (r*r) for v,r in zip(diffs,(2,3,p)))
    counts[(extra,p%4)] += 1
    if p in (7,13,19,29,31):
        print("p, indices j for 2,3,p, exact trace differences:",
              p, (j2,1,jp), diffs)
print("Trace formulas verified through 2000, counts by (extra Phi12,p mod 4):",
      dict(counts), flush=True)

p = 31
H = P((1+x)*(1+x**p)-x**16).exquo(phi3)
for q in s.primerange(2, 4000):
    F = H.set_modulus(q)
    if F.is_irreducible:
        from sympy.polys.galoistools import gf_pow_mod
        from sympy.polys.domains import ZZ
        a = [int(c)%q for c in H.all_coeffs()]
        def frob(k):
            v = gf_pow_mod([1,0], q**k, a, q, ZZ)
            return s.Poly.from_list(v,x,modulus=q)
        X = s.Poly(x,x,modulus=q)
        check = [(i,(frob(i)-X).gcd(F).degree()) for i in (6,10,15)]
        print("p=31 base Rabin certificate: characteristic", q, "degree", F.degree(),
              "gcd degrees", check, "Frobenius^30 fixes x:", frob(30)==X, flush=True)
        assert all(d == 0 for i,d in check) and frob(30) == X
        break
else:
    print("No single irreducible reduction for H31 in the tested range.", flush=True)

# Measure how much one binary distinct-degree factorization alone can
# certify for the remaining trace polynomials, without factoring over Q.
def rem(a,b):
    d = b.bit_length()
    while a.bit_length() >= d:
        a ^= b << (a.bit_length()-d)
    return a

def quo(a,b):
    q, d = 0, b.bit_length()
    while a.bit_length() >= d:
        k = a.bit_length()-d
        q ^= 1<<k
        a ^= b<<k
    assert a == 0
    return q

def gcd(a,b):
    while b:
        a,b = b,rem(a,b)
    return a

sqbyte = [sum(((v>>i)&1)<<(2*i) for i in range(8)).to_bytes(2,"little")
          for v in range(256)]
def square(a):
    bs = a.to_bytes((a.bit_length()+7)//8,"little")
    return int.from_bytes(b"".join(sqbyte[v] for v in bs),"little")

def trace_mod2(p):
    u,v = 0,2
    for _ in range(1,(p+1)//2):
        u,v = v,(v<<1)^u
    return quo(u^v^1, 15 if p%24 in (5,19) else 3)

def ddf(f):
    d, h, out = 1, 2, []
    while 2*d <= f.bit_length()-1:
        h = rem(square(h),f)
        g = gcd(h^2,f)
        while g != 1:
            n = g.bit_length()-1
            assert n%d == 0
            out.extend([d]*(n//d))
            f = quo(f,g)
            g = gcd(f,g)
        d += 1
    if f > 1:
        out.append(f.bit_length()-1)
    return out

start = time.monotonic()
cert, ntested, last = [], 0, None
for p in s.primerange(479,3001):
    f = trace_mod2(p)
    ds = ddf(f)
    assert sum(ds) == f.bit_length()-1
    if len(ds) == 1:
        cert.append(p)
    if ntested < 12:
        print("p",p,"binary trace factor degrees with multiplicity:",ds)
    ntested += 1
    last = p
    if time.monotonic()-start > 150:
        break
print("Binary trace sweep:",ntested,"primes from 479 through",last,
      "; irreducible modulo 2:",cert, flush=True)
```
