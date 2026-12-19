```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
import signal
import time
import numpy as np
import sympy as s

try:
    from flint import nmod_poly
except ImportError:
    nmod_poly = None

x = s.symbols("x")
def P(f):
    return s.Poly(f, x, domain=s.ZZ)

def trace(p):
    k = (p+1)//2
    h = [0]*(k+1)
    for n in (k, k-1):
        a = 1
        for j in range(n//2+1):
            h[n-2*j] += a
            if 2*j+2 <= n:
                a = -a*(n-2*j)*(n-2*j-1)//((j+1)*(n-j-1))
    h[0] -= 1
    for g in ([1, 1],) + (([-3, 0, 1],) if p % 24 in (5, 19) else ()):
        d = len(g)-1
        q = [0]*(len(h)-d)
        for i in reversed(range(len(q))):
            q[i] = h[i+d]
            for j in range(d):
                h[i+j] -= q[i]*g[j]
        assert not any(h[:d])
        h = q
    return h

def pattern(h, ell):
    if nmod_poly is not None:
        _, fs = nmod_poly([a % ell for a in h], ell).factor()
        if all(e == 1 for f, e in fs):
            return sorted(f.degree() for f, e in fs)
        return None

    d = len(h)-1
    f = np.array([a % ell for a in h], dtype=np.int64)
    if ell == 2:
        W = 1
        def pack(v):
            return int.from_bytes(np.packbits(v.astype("uint8"), bitorder="little").tobytes(), "little")
    else:
        bits = ell.bit_length()
        shift = (ell**3).bit_length()
        inv = ((1 << shift)+ell-1)//ell
        W = next(w for w in (8, 16, 32, 64) if w >= shift+bits+1)
        ones = ((1 << (W*(d+1)))-1)//((1 << W)-1)
        mask = ((1 << bits)-1)*ones
        def pack(v):
            return int.from_bytes(v.astype("<u"+str(W//8)).tobytes(), "little")

    def division(a, b, want_quot=False):
        db = (b.bit_length()-1)//W
        u = 0
        if ell != 2:
            bi = pow(b >> (db*W), -1, ell)
        while a:
            da = (a.bit_length()-1)//W
            if da < db:
                break
            j = (da-db)*W
            if ell == 2:
                a ^= b << j
                if want_quot:
                    u |= 1 << j
            else:
                c = ((a >> (da*W))*bi) % ell
                a += ((ell-c)*b) << j
                a -= ell*(((a*inv) >> shift) & mask)
                if want_quot:
                    u |= c << j
        return u, a

    def gcd(a, b):
        while b.bit_length() > W:
            a, b = b, division(a, b)[1]
        return b or a

    rem = pack(f)
    if gcd(rem, pack(np.arange(1, d+1)*f[1:] % ell)).bit_length() > W:
        return None
    high = np.empty((ell, d), dtype=np.int64)
    high[0] = (-f[:d]) % ell
    for i in range(1, ell):
        v = high[i-1]
        high[i] = (np.r_[0, v[:-1]]-v[-1]*f[:d]) % ell
    F = np.zeros((d, d), dtype=np.int64)
    F[0, 0] = 1
    buf = np.zeros(d+ell, dtype=np.int64)
    for i in range(1, d):
        buf[ell:] = F[i-1]
        F[i] = (buf[:d]+buf[d:] @ high) % ell
    # Every floating-point product and sum here is an integer below 2^53.
    assert d*(ell-1)**2 < 2**53
    F = np.ascontiguousarray(F.T, dtype=np.float64)
    v = np.zeros(d, dtype=np.float64)
    v[1] = 1
    sizes, i = [], 1
    while 2*i <= (rem.bit_length()-1)//W:
        v = (F @ v) % ell
        w = v.astype(np.int64)
        w[1] = (w[1]-1) % ell
        g = gcd(rem, pack(w))
        dg = (g.bit_length()-1)//W
        if dg:
            assert dg % i == 0
            sizes.extend([i]*(dg//i))
            rem, residue = division(rem, g, True)
            assert residue == 0
        i += 1
    if rem.bit_length() > W:
        sizes.append((rem.bit_length()-1)//W)
    assert sum(sizes) == d
    return sorted(sizes)

for p in (11, 29):
    h = trace(p)
    for ell in (2, 3, 5, 7):
        fs = s.Poly.from_list(h[::-1], x, modulus=ell).factor_list()[1]
        ref = sorted(g.degree() for g, e in fs) if all(e == 1 for g, e in fs) else None
        assert pattern(h, ell) == ref

class Budget(Exception):
    pass
def stop(*args):
    raise Budget
signal.signal(signal.SIGALRM, stop)

deadline = time.monotonic()+245
passed, pending = [], []
last = 401
for p in s.primerange(402, 5004):
    left = deadline-time.monotonic()
    if left < 1:
        break
    signal.setitimer(signal.ITIMER_REAL, min(left, 15))
    last = p
    stage = "modular trace"
    try:
        h = trace(p)
        d = len(h)-1
        possible = (1 << (d+1))-1
        cert = []
        for ell in s.primerange(2, 73):
            ds = pattern(h, ell)
            if ds is None:
                continue
            mask = 1
            for j in ds:
                mask |= mask << j
            if possible & mask != possible:
                possible &= mask
                cert.append((ell, ds))
            if possible == 1+(1 << d):
                break
        else:
            stage = "rational factorization"
            n = 3*p
            C = P(x**4-x*x+1 if p % 24 in (5, 19) else 1)
            R = P((1+x)*(1+x**p)-x**((p+1)//2)).exquo(P(1+x+x*x)*C)
            unit, fs = R.factor_list()
            assert unit == 1
            if fs != [(R, 1)]:
                S = P(s.cyclotomic_poly(n, x)+s.cyclotomic_poly(2*n, x))
                full = C
                noncycl = []
                for g, e in fs:
                    full *= g**e
                    if not g.is_cyclotomic:
                        noncycl.append((g, e))
                assert S == 2*full.compose(P(x*x))
                print("BASE SPLIT n,m:", n, 2*n, "C:", C.as_expr(),
                      "R factors (substitute x^2):",
                      [(g.as_expr(), e, g.is_cyclotomic) for g, e in fs], flush=True)
                if sum(e for g, e in noncycl) >= 2:
                    break
                pending.append((p, "unexpected cyclotomic factor"))
                continue
        passed.append(p)
        if len(passed) == 1 or len(passed) % 25 == 0:
            print("p", p, "trace degree", d, "certificate", cert, flush=True)
    except Budget:
        pending.append((p, stage))
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)

print("Additional complete towers:", len(passed), "last prime attempted:", last)
print("All primes from 409 through", last, "were certified except:",
      sorted(set(s.primerange(402, last+1))-set(passed)))
print("Pending:", pending)
```
