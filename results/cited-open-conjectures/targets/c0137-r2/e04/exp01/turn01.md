```python
import importlib.util
import signal
import time
from collections import Counter
import sympy as sp

t = sp.symbols("t")
P = lambda a: sp.Poly(a, t, domain=sp.ZZ)
X = P(t)
den = X * (X + 1)
primes = list(sp.primerange(5, 352))
traces = {}
a, b = P(2), X
for j in range(2, max(primes) + 1):
    a, b = b, X*b - a
    if j in primes:
        T = ((2*X + 1)*b + X).exquo(den)
        assert T.degree() == j-1 and T.LC() == 2 and T.content() == 1
        traces[j] = T

class Limit(Exception):
    pass

def expired(*_):
    raise Limit

signal.signal(signal.SIGALRM, expired)
print("python-flint:", importlib.util.find_spec("flint") is not None, flush=True)
start = time.monotonic()
settled, skipped, exceptional = [], [], []
order = [127, 131, 137] + [p for p in primes if p not in (127, 131, 137)]
for p in order:
    if time.monotonic() - start > 244:
        break
    T = traces[p]
    try:
        signal.alarm(12)
        c, fs = T.factor_list()
        assert c == 1
        if len(fs) == 1 and fs[0][1] == 1:
            # One interior real trace root rules out splitting the reciprocal lift.
            z = sp.Rational(2*p*p-9, p*p)
            assert T.eval(2) == 2 and T.eval(z) < 0
            settled.append(p)
        else:
            profile = [(h.degree(), h.LC(), e) for h,e in fs]
            exceptional.append(p)
            print("TRACE SPLIT", p, profile,
                  [(str(h.as_expr()), e) for h,e in fs if h.degree() <= 30],
                  flush=True)
    except Limit:
        skipped.append(p)
    finally:
        signal.alarm(0)
    if (len(settled) + len(skipped) + len(exceptional)) % 10 == 0:
        print("progress", p, "irreducible", len(settled), "timeouts", skipped, flush=True)
print("IRREDUCIBLE TRACE AND LIFT:", sorted(settled))
print("TRACE SPLITS:", exceptional, "TIMEOUTS:", skipped)
print("UNTRIED:", sorted(set(primes)-set(settled)-set(skipped)-set(exceptional)))
```
