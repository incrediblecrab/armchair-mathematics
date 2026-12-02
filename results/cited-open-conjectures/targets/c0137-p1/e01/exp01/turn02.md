```python
import time, signal
import numpy as np
import sympy as s
from math import lcm

x = s.symbols("x")
def P(f):
    return s.Poly(f, x, domain=s.ZZ)

def inflate(f, k):
    return s.Poly.from_dict({(i*k,): c for (i,), c in f.terms()}, x, domain=s.ZZ)

def trim(v):
    nz = np.flatnonzero(v)
    return v[:int(nz[-1])+1] if len(nz) else v[:0]

def divrem(a, b, ell):
    d = len(b)-1
    inv = pow(int(b[-1]), -1, ell)
    a = a.copy()
    q = np.zeros(max(0, len(a)-d), dtype=np.int64)
    for j in range(len(q)-1, -1, -1):
        z = int(a[j+d])*inv % ell
        q[j] = z
        if z:
            a[j:j+d] -= z*b[:d]
    return trim(q), trim(a[:d] % ell)

def gcd(a, b, ell):
    while len(b) > 1:
        a, b = b, divrem(a, b, ell)[1]
    return b if len(b) else a

def degree_pattern(coeff, ell):
    f = np.array([a % ell for a in coeff], dtype=np.int64)
    d = len(f)-1
    der = trim((np.arange(1, d+1)*f[1:]) % ell)
    if len(gcd(f, der, ell)) > 1:
        return None
    # Row j of F represents X^(ell*j) mod f, so v @ F is Frobenius.
    high = np.empty((ell, d), dtype=np.int64)
    high[0] = (-f[:d]) % ell
    for j in range(1, ell):
        v = high[j-1]
        high[j] = (np.r_[0, v[:-1]] - v[-1]*f[:d]) % ell
    F = np.zeros((d, d), dtype=np.int64)
    F[0, 0] = 1
    buf = np.zeros(d+ell, dtype=np.int64)
    for j in range(1, d):
        buf[ell:] = F[j-1]
        F[j] = (buf[:d] + buf[d:] @ high) % ell
    X = np.zeros(d, dtype=np.int64)
    X[1] = 1
    v, h, sizes, i = X, f, [], 1
    while 2*i <= len(h)-1:
        v = (v @ F) % ell
        g = gcd(h, trim((v-X) % ell), ell)
        dg = len(g)-1
        if dg:
            assert dg % i == 0
            sizes.extend([i]*(dg//i))
            h, rem = divrem(h, g, ell)
            assert not len(rem)
        i += 1
    if len(h) > 1:
        sizes.append(len(h)-1)
    assert sum(sizes) == d
    return sizes

def trace_coeffs(p, eps):
    # D_j(y + y^-1) = y^j + y^-j; A/y^k = D_k + D_(k-1) - 1.
    k = (p+1)//2
    prev, cur = [2], [0, 1]
    for _ in range(2, k+1):
        nxt = [0] + cur
        for j, c in enumerate(prev):
            nxt[j] -= c
        prev, cur = cur, nxt
    for j, c in enumerate(prev):
        cur[j] += c
    cur[0] -= 1
    H = s.Poly.from_list(cur[::-1], x, domain=s.ZZ)
    H = H.exquo(P(x+1))
    if eps:
        H = H.exquo(P(x*x-3))
    return list(map(int, H.all_coeffs()[::-1]))

def trace_certificate(h, check=False):
    d = len(h)-1
    possible = (1 << (d+1))-1
    used = []
    for ell in s.primerange(2, 114):
        sizes = degree_pattern(h, ell)
        if sizes is None:
            continue
        if check:
            ref = s.Poly.from_list(h[::-1], x, modulus=ell).factor_list()[1]
            assert sorted(sizes) == sorted(g.degree() for g, e in ref for _ in range(e))
        mask = 1
        for j in sizes:
            mask |= mask << j
        if possible & mask != possible:
            used.append(ell)
            possible &= mask
        if possible == 1 + (1 << d):
            return used
    return None

def witness(p, q, eps):
    k = (p+1)//2
    for j in range(1, 200001//q+1):
        ell = j*q+1
        if not s.isprime(ell):
            continue
        for r in range(2, ell):
            u = pow(r, p, ell)
            v = pow(r, k, ell)
            if ((1+r)*(1+u)-v) % ell:
                continue
            power = pow(r, j, ell)
            if power == 1:
                continue
            den = (1+r+r*r) % ell
            if eps:
                den = den*(1-r*r+pow(r, 4, ell)) % ell
            if not den:
                continue
            der = ((1+u)*r + (1+r)*p*u - k*v)*pow(r*den, -1, ell) % ell
            if der:
                return ell, r, der, power
    return None

def inspect_split(p, q, R, C):
    fs = inflate(R, q).factor_list()[1]
    L = lcm(2, q)
    n = 3*p*(L//2)
    full = P(s.cyclotomic_poly(n, x) + s.cyclotomic_poly(2*n, x))
    product = P(1)
    for g, e in fs:
        product *= g**e
    assert full == 2*inflate(C, L)*inflate(product, L//q)
    print("EXACT FACTORS", p, q, "n,m", n, 2*n, "C", C.as_expr(),
          [(g.as_expr(), e, g.is_cyclotomic) for g, e in fs], flush=True)
    return sum(e for g, e in fs if not g.is_cyclotomic) > 1

class Budget(Exception):
    pass
def alarm(*args):
    raise Budget
signal.signal(signal.SIGALRM, alarm)
deadline = time.monotonic()+248
covered, pending = [], []
for p in s.primerange(53, 402):
    left = deadline-time.monotonic()
    if left < 1:
        break
    signal.setitimer(signal.ITIMER_REAL, min(12, left))
    stage = "base"
    try:
        eps = p % 24 in (5, 19)
        C = P(x**4-x*x+1 if eps else 1)
        R = P((1+x)*(1+x**p)-x**((p+1)//2)).exquo(P(x*x+x+1)*C)
        h = trace_coeffs(p, eps)
        assert 2*(len(h)-1) == R.degree()
        cert = trace_certificate(h, check=(p==53))
        if cert is None:
            fs = R.factor_list()[1]
            if fs != [(R, 1)]:
                if inspect_split(p, 1, R, C):
                    break
                pending.append((p, "recheck cyclotomic removal"))
                continue
        # The trace has a real root in (-2,2): A(e^{it})e^{-ikt}
        # is 3 at 0 and -1 at pi/p; neither removed factor vanishes there.
        # Thus a root t of the irreducible trace has nonsquare t^2-4.
        ws = []
        for q in (2, 3, p):
            stage = f"q={q}"
            w = witness(p, q, eps)
            if w is None:
                if inspect_split(p, q, R, C):
                    break
            ws.append(w)
        else:
            covered.append(p)
            if p < 70 or len(covered) % 10 == 0:
                print("full tower", p, "trace degree", len(h)-1,
                      "base certificate primes", cert, "witnesses", ws, flush=True)
            continue
        break
    except Budget:
        pending.append((p, stage))
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
print("ALL HEIGHTS CERTIFIED, extra primes:", covered)
print("pending among attempted:", pending)
```
