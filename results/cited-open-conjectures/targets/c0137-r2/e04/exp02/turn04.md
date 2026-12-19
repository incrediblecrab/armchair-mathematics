```python
import signal
import time
from collections import Counter
import sympy as s
from sympy.polys.galoistools import gf_ddf_zassenhaus

t = s.symbols("t")
T = s.Poly(t, t, domain=s.ZZ)
one = T**0
limit = 1021
L = [2*one, T]
for i in range(2, (limit+1)//2+1):
    L.append(T*L[-1]-L[-2])

def residual_trace(p):
    j = (p+1)//2
    eps = int(p % 24 in (5, 19))
    return (L[j]+L[j-1]-one).exquo((T+1)*(T*T-3)**eps)

class Timeout(Exception):
    pass

def expired(*_):
    raise Timeout()

signal.signal(signal.SIGALRM, expired)
start = time.monotonic()

# A short independently checkable degree certificate for a new index.
# Equal-degree splitting is unnecessary: a DDF block of degree kd
# contains exactly k irreducibles of degree d, for squarefree reduction.
def modular_certificate(p):
    H = residual_trace(p)
    n = H.degree()
    possible = (1 << (n+1))-1
    certificate = []
    for q in s.primerange(2, 60):
        f = H.set_modulus(q)
        if f.gcd(f.diff()).degree() > 0:
            continue
        blocks = gf_ddf_zassenhaus([int(c) % q for c in H.all_coeffs()], q, s.ZZ)
        degrees = [d for block, d in blocks for _ in range((len(block)-1)//d)]
        assert sum(degrees) == n
        mask = 1
        for d in degrees:
            mask |= mask << d
        if possible & mask != possible:
            certificate.append((q, degrees))
            possible &= mask
        if possible == (1 | (1 << n)):
            print("Trace degree certificate:", p, n, certificate, flush=True)
            return
    print("Inconclusive modular certificate:", p, possible.bit_count()-2, flush=True)

signal.setitimer(signal.ITIMER_REAL, 45)
try:
    modular_certificate(521)
except Timeout:
    print("Modular certificate timed out; using exact integer factorization.", flush=True)
finally:
    signal.setitimer(signal.ITIMER_REAL, 0)

# First close the gaps in the first run, then go beyond its upper bound.
# The quartic obstruction from the preceding run applies throughout this range.
todo = [*s.primerange(11, 241), *s.primerange(510, limit+1)]
single, skipped = [], []
for p in todo:
    left = 267-(time.monotonic()-start)
    if left < 1:
        break
    signal.setitimer(signal.ITIMER_REAL, min(left, 19))
    try:
        H = residual_trace(p)
        unit, ff = H.factor_list()
        assert unit == 1
        if len(ff) != 1 or ff[0][1] != 1:
            print("COUNTEREXAMPLE:", p, [(h.as_expr(), e) for h, e in ff], flush=True)
            break
        single.append(p)
        if p > 509 or p == 239:
            print("Certified p =", p, "trace degree =", H.degree(), flush=True)
    except Timeout:
        skipped.append(p)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)

print("Single irreducible residual traces:", single, flush=True)
print("Timed out, not certified:", skipped, flush=True)
```
