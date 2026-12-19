```python
import time
from collections import Counter
import sympy as s

# Compute H exactly in Z[t], coefficients in ascending order.
def residual(p):
    j = (p+1)//2
    a = [0]*(j+1)
    for n in (j, j-1):
        c = 1
        for k in range(n//2+1):
            a[n-2*k] += c
            if n-2*k >= 2:
                c = -c*(n-2*k)*(n-2*k-1)//((n-k-1)*(k+1))
    a[0] -= 1
    for d, c in [(1, 1)] + ([(2, -3)] if p % 24 in (5, 19) else []):
        # Exact division by t^d+c.
        for i in range(len(a)-1, d-1, -1):
            a[i-d] -= c*a[i]
        assert a[:d] == [0]*d
        a = a[d:]
    return a

# Berlekamp factor degrees. Pack a whole vector of F_q coordinates in an
# integer so each Gaussian-elimination row addition uses a few integer ops.
def factor_degrees(coeff, q):
    n = len(coeff)-1
    k = (q-1).bit_length()
    w = 1 if q == 2 else k+1
    cut = n*w
    if q == 2:
        def add(a, b):
            return a ^ b
    else:
        lanes = ((1 << ((2*n+3)*w))-1)//((1 << w)-1)
        pad = ((1 << k)-q)*lanes
        def add(a, b):
            z = a+b
            return z-q*(((z+pad) >> k) & lanes)

    def scale(a, c):
        out = 0
        while c > 1:
            if c & 1:
                out = add(out, a)
            a = add(a, a)
            c >>= 1
        return add(out, a) if c and out else (a if c else out)

    def dg(a):
        return (a.bit_length()-1)//w

    def pack(a):
        return sum((c % q) << (w*i) for i,c in enumerate(a))

    def monic(a):
        c = a >> (w*dg(a))
        return scale(a, pow(c, -1, q)) if c != 1 else a

    def divide(a, b, want=False):
        db = dg(b)
        inv = pow(b >> (db*w), -1, q)
        quot = 0
        while a:
            da = dg(a)
            if da < db:
                break
            c = ((a >> (da*w))*inv) % q
            shift = (da-db)*w
            if want:
                quot |= c << shift
            a = add(a, scale(b, q-c) << shift)
        return a, quot

    def gcd(a, b):
        while b >= 1 << w:
            a, b = b, divide(a, b)[0]
        return 1 if b else monic(a)

    f = pack(coeff)
    if gcd(f, pack([i*coeff[i] for i in range(1,n+1)])) != 1:
        return None
    def multiples(v):
        arr = [0, v]
        for _ in range(2,q):
            arr.append(add(arr[-1], v))
        return arr

    fm = multiples(f)
    piv = [None]*n
    kernel = []
    power = 1
    for i in range(n):
        unit = 1 << (w*i)
        v = (add(power, (q-1)*unit) << cut) | unit
        while v.bit_length() > cut:
            d = dg(v)
            c = v >> (w*d)
            row = piv[d-n]
            if row is None:
                piv[d-n] = multiples(scale(v, pow(c, -1, q)))
                break
            v = add(v, row[q-c])
        else:
            assert v
            kernel.append(v)
        for _ in range(q):
            power <<= w
            c = power >> cut
            if c:
                power = add(power, fm[q-c])

    factors = [f]
    for v in kernel:
        if len(factors) == len(kernel):
            break
        if dg(v) == 0:
            continue
        new = []
        for h in factors:
            for c in range(q-1):
                g = gcd(h, add(v, (-c) % q))
                if g == h:
                    break
                if g != 1:
                    r, h = divide(h, g, True)
                    assert r == 0
                    new.append(g)
            new.append(h)
        factors = new
    assert len(factors) == len(kernel) and sum(map(dg, factors)) == n
    return sorted(map(dg, factors))

# Cross-check the packed implementation against an independent factorizer.
t = s.symbols('t')
for p in (7, 19, 47, 101):
    a = residual(p)
    for q in (2,3,5,7,11,13):
        deg = factor_degrees(a, q)
        ff = s.Poly.from_list(a[::-1], t, modulus=q).factor_list()[1]
        expect = sorted(h.degree() for h,e in ff) if all(e == 1 for h,e in ff) else None
        assert deg == expect, (p, q, deg, expect)

def certify(p):
    a = residual(p)
    n = len(a)-1
    poss = (1 << (n+1))-1
    cert = []
    for q in (2,3,5,7,11,13,17,19,23,29,31):
        degrees = factor_degrees(a, q)
        if degrees is None:
            continue
        mask = 1
        for d in degrees:
            mask |= mask << d
        if poss & mask != poss:
            poss &= mask
            cert.append((q,degrees))
        if poss.bit_count() == 2:
            return cert, []
    return cert, [i for i in range(1,n//2+1) if poss >> i & 1]

start = time.monotonic()
stats, unresolved = Counter(), []
last = None
for p in s.primerange(511, 2004):
    if time.monotonic()-start > 247:
        break
    cert, undecided = certify(p)
    last = p
    if undecided:
        unresolved.append((p, undecided))
        print("Not certified:", p, undecided, flush=True)
    else:
        stats[len(cert)] += 1
        if p in (521,563,1009,1021,1499,1999):
            print("Irreducible trace certificate", p, cert, flush=True)
    if (sum(stats.values())+len(unresolved)) % 25 == 0:
        print("Through", p, "certified", sum(stats.values()), flush=True)
print("All primes 511 through", last, "tested; certificate sizes", dict(stats),
      "unresolved", unresolved, flush=True)
```
