```python
import ast
import ctypes.util
import importlib.util
import math
import shutil
import signal
import subprocess
import time
from collections import Counter
from functools import cache
import sympy as s
from sympy.polys import galoistools as gf
from sympy.polys.domains import ZZ

started = time.monotonic()
has_flint = importlib.util.find_spec("flint") is not None
gp = shutil.which("gp")
print("arithmetic backends:", has_flint, gp,
      {k: ctypes.util.find_library(k) for k in ("flint", "ntl", "pari")}, flush=True)
if has_flint:
    import flint

cases = []
for u in range(3, 30001, 2):
    f = s.factorint(u)
    if len(f) >= 4 and max(f.values()) == 1:
        cases.append((u, tuple(sorted(f))))
print("eligible:", len(cases), "by omega:", dict(Counter(len(p) for _, p in cases)),
      "first:", cases[:4], "last:", cases[-1], flush=True)

@cache
def ds(n):
    return tuple(map(int, s.divisors(n)))

@cache
def mu(n):
    return int(s.mobius(n))

@cache
def phi(n):
    return int(s.totient(n))

@cache
def cyclo_at_two(n):
    return ((1 << n) - 1) // math.prod(cyclo_at_two(d) for d in ds(n) if d < n)

def cyclo(n):
    if n == 1:
        return [-1, 1]
    D = phi(n)
    a = [1] + [0]*D
    for d in ds(n):
        m = mu(n//d)
        if m == 1:
            for j in range(D, d-1, -1):
                a[j] -= a[j-d]
        elif m == -1:
            for j in range(d, D+1):
                a[j] += a[j-d]
    assert a[-1] == 1
    return a

def divide(a, b):
    assert b[-1] == 1
    if len(a) < len(b):
        return None
    v = a.copy()
    q = [0]*(len(a)-len(b)+1)
    terms = [(i, c) for i, c in enumerate(b) if c]
    for k in reversed(range(len(q))):
        q[k] = t = v[k+len(b)-1]
        if t:
            for j, c in terms:
                v[k+j] -= t*c
    return None if any(v) else q

def strip(e):
    D = len(e)-1
    # phi(n)^2 >= n/2. Bound n/phi(n) by filling the smallest primes first.
    a = b = 1
    for p in s.primerange(2, 100):
        p = int(p)
        if a*p > 2*D*D:
            break
        a *= p
        b *= p-1
    h = e
    val = sum(c << j for j, c in enumerate(h))
    assert val != 0
    removed = []
    for n in range(1, D*a//b+1):
        if phi(n) >= len(h) or val % cyclo_at_two(n):
            continue
        c = cyclo(n)
        while (q := divide(h, c)) is not None:
            removed.append(n)
            h = q
            val //= cyclo_at_two(n)
    return h, removed

def trace(h):
    d = (len(h)-1)//2
    assert len(h) == 2*d+1 and h == h[::-1]
    t = [h[d]] + [0]*d
    a, b = [2], [0, 1]
    for k in range(1, d+1):
        c = h[d+k]
        if c:
            for j, v in enumerate(b):
                t[j] += c*v
        a, b = b, [0]+b
        for j, v in enumerate(a_prev if False else ()):
            pass
        # The previous C_(k-1) is needed in C_(k+1).
        if k == 1:
            b[0] -= 2
        else:
            for j, v in enumerate(prev):
                b[j] -= v
        prev = a
    return t

def partition(t, p):
    if has_flint:
        fac = flint.nmod_poly([v % p for v in t], p).factor()[1]
        return sorted(int(f.degree()) for f, m in fac for _ in range(m))
    if gp:
        v = str([a % p for a in t])
        cmd = (f"f=factormod(Polrev({v}),{p});"
               "print(vector(matsize(f)[1],i,[poldegree(f[i,1]),f[i,2]]));\n")
        out = subprocess.run([gp, "-q", "-f"], input=cmd, text=True,
                             capture_output=True, check=True)
        return sorted(d for d, m in ast.literal_eval(out.stdout.strip()) for _ in range(m))
    f = [a % p for a in reversed(t)]
    out = []
    for sq, m in gf.gf_sqf_list(f, p, ZZ)[1]:
        for block, d in gf.gf_ddf_zassenhaus(sq, p, ZZ):
            out.extend([d]*(m*((len(block)-1)//d)))
    return sorted(out)

def unit_root_witness(t):
    # Sign change at rational points gives a conjugate strictly between -2 and 2.
    old = None
    for k in range(-32, 33):
        v, scale = t[-1], 1
        for c in reversed(t[:-1]):
            scale *= 16
            v = v*k+c*scale
        if v:
            if old and (v > 0) != old[1]:
                return (old[0], k, 16)
            old = (k, v > 0)

def lifts(h, primes):
    # Reverse characteristic polynomial h = product_j (1-X^j)^a_j.
    # A_r(h)/h = product_j ((1-X^j)^r/(1-X^(r*j)))^a_(r*j).
    # At the first j with a_(r*j) nonzero mod r, the discrepancy is -r*a_(r*j).
    pows = [0]
    unresolved = set(primes)
    witnesses = {}
    for n in range(1, max(primes)*20+1):
        z = -(n*h[n] if n < len(h) else 0)
        z -= sum(h[i]*pows[n-i] for i in range(1, min(n, len(h))))
        pows.append(z)
        if any(n % r == 0 for r in unresolved):
            e, rem = divmod(sum(mu(d)*pows[n//d] for d in ds(n)), n)
            assert rem == 0
            for r in sorted(unresolved):
                if n % r == 0 and n//r < len(h) and e % r:
                    witnesses[r] = (n//r, (-r*e) % (r*r))
                    unresolved.remove(r)
        if not unresolved:
            break
    return witnesses, sorted(unresolved)

def reciprocal_lift(t):
    d = len(t)-1
    h = [0]*(2*d+1)
    for k, c in enumerate(t):
        if c:
            for j in range(k+1):
                h[d-k+2*j] += c*math.comb(k, j)
    return h

def alarm(*_):
    raise TimeoutError("batch deadline")

signal.signal(signal.SIGALRM, alarm)
signal.alarm(265)
done = 0
try:
    for u, ps in cases:
        E = cyclo(u)[::2]
        H, removed = strip(E)
        if H == [1]:
            print("constant remainder", u, removed, flush=True)
            done += 1
            continue
        T = trace(H)
        d = len(T)-1
        assert T[-1] == 1
        if done == 0:
            assert reciprocal_lift(T) == H
        allowed = (1 << (d+1))-1
        partitions = []
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
            degs = partition(T, p)
            assert sum(degs) == d
            bits = 1
            for j in degs:
                bits |= bits << j
            allowed &= bits
            partitions.append((p, degs))
            if allowed.bit_count() == 2:
                break
        if allowed.bit_count() != 2:
            x = s.Symbol("x")
            if has_flint:
                fac = [(list(map(int, f.coeffs())), int(m))
                       for f, m in flint.fmpz_poly(T).factor()[1]]
            else:
                fac = [(list(map(int, reversed(f.all_coeffs()))), int(m))
                       for f, m in s.Poly.from_list(T[::-1], x, domain=ZZ).factor_list()[1]]
            if sum(m for _, m in fac) > 1:
                b = reciprocal_lift(fac[0][0])
                q = divide(H, b)
                assert q is not None and min(len(b), len(q)) > 1
                print("BASE HIT", (u, 2*u), "removed from E", removed,
                      "2*B(x^2)*Q(x^2), B,Q ascending:", b, q, flush=True)
                break
        w = unit_root_witness(T)
        if w is None:
            print("trace irreducible; check quadratic extension", u, removed, flush=True)
            break
        cert, pending = lifts(H, (2,)+ps)
        print("u", u, "stripped orders", removed, "degH", len(H)-1,
              "trace primes", [p for p, _ in partitions], "unit witness", w,
              "lift witnesses (index,residue)", cert, "unresolved", pending, flush=True)
        if done == 0:
            print("first trace partitions:", partitions, flush=True)
        if pending:
            break
        done += 1
        if time.monotonic()-started > 235:
            break
except TimeoutError:
    print("deadline at u =", u, flush=True)
finally:
    signal.alarm(0)
print("completed prefix:", done, "elapsed:", round(time.monotonic()-started, 2), flush=True)
```
