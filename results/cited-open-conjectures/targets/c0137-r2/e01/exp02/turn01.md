```python
import math
import signal
import time
from collections import Counter
from functools import lru_cache
import sympy as s
from sympy.external.gmpy import GROUND_TYPES

start = time.monotonic()
x = s.Symbol("x")
U = [u for u in range(251, 1501, 2)
     if not s.isprime(u) and s.mobius(u) != 0 and s.totient(u) <= 480]
U.remove(255)
U.insert(0, 255)
print("eligible", len(U), "backend", GROUND_TYPES, flush=True)

# Coefficient lists are in ascending order.
@lru_cache(None)
def phi(n):
    return tuple(map(int, reversed(s.cyclotomic_poly(n, x, polys=True).all_coeffs())))

def ev(a, t):
    v = 0
    for c in reversed(a):
        v = v*t + c
    return v

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def divide(a, b):
    r = list(a)
    q = [0] * (len(a)-len(b)+1)
    for j in reversed(range(len(q))):
        q[j] = v = r[j+len(b)-1]
        if v:
            for i, c in enumerate(b):
                r[j+i] -= v*c
    return q if not any(r) else None

# phi(k) >= sqrt(k/2), so this table misses no possible cyclotomic factor.
D = max(int(s.totient(u))//2 for u in U)
orders = [(k, phi(k), ev(phi(k), 2))
          for k, d in enumerate(s.sieve.totientrange(1, 2*D*D+1), 1) if d <= D]

def trace(a):
    k = (len(a)-1)//2
    assert len(a) == 2*k+1 and a == a[::-1]
    H = [a[k]] + [0]*k
    prev, cur = [2], [0, 1]
    for j in range(1, k+1):
        for i, c in enumerate(cur):
            H[i] += a[k+j]*c
        nxt = [0]+cur
        for i, c in enumerate(prev):
            nxt[i] -= c
        prev, cur = cur, nxt
    return H

def sturm(H):
    # Positive scaling of signed remainders preserves Sturm variations.
    signs = [[], [], []]
    a, b = H, [i*H[i] for i in range(1, len(H))]
    while a:
        for col, val in zip(signs, (a[-1]*(-1)**(len(a)-1), ev(a, -2), ev(a, 2))):
            if val:
                col.append(val > 0)
        if not b:
            break
        B = b if b[-1] > 0 else [-v for v in b]
        r = a[:]
        while len(r) >= len(B):
            j, c = len(r)-len(B), r[-1]
            r = [B[-1]*v for v in r]
            for i, v in enumerate(B):
                r[j+i] -= c*v
            trim(r)
            if r:
                content = math.gcd(*r)
                r = [v//content for v in r]
        a, b = b, [-v for v in r]
    V = [sum(i != j for i, j in zip(col, col[1:])) for col in signs]
    assert ev(H, -2) and ev(H, 2)
    return V[0]-V[1], V[1]-V[2]

def local(a, trace_lift=False):
    for p in s.primerange(3, 300):
        for t in range(1 if not trace_lift else 0, p):
            v = (t*t-4 if trace_lift else t) % p
            if pow(v, (p-1)//2, p) != p-1:
                continue
            y = dy = 0
            for c in reversed(a):
                dy, y = (dy*t+y) % p, (y*t+c) % p
            if y == 0 and dy:
                return p, t
    return None

class FactorBudget(Exception):
    pass

def expired(*_):
    raise FactorBudget

signal.signal(signal.SIGALRM, expired)
def factors(a, seconds):
    seconds = min(seconds, 245-(time.monotonic()-start))
    if seconds < 0.05:
        return None
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try:
        unit, fs = s.Poly.from_list(a[::-1], x, domain=s.ZZ).factor_list()
        assert unit == 1
        return [(list(map(int, reversed(f.all_coeffs()))), e) for f, e in fs]
    except FactorBudget:
        return None
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)

rows = []
for u in U:
    P, Q = phi(u), phi(2*u)
    E = list(P[::2])
    assert len(P) == len(Q) and all(
        a+b == (0 if j%2 else 2*E[j//2]) for j, (a,b) in enumerate(zip(P,Q)))
    h, C, value = E, [], ev(E, 2)
    for k, f, v in orders:
        while len(f) <= len(h) and value % v == 0:
            q = divide(h, f)
            if q is None:
                break
            C.append(k)
            h, value = q, value//v
    if len(h) == 1:
        assert h == [1]
        rows.append((u, C, h, [], 0, 0))
    else:
        H = trace(h)
        nleft, ninside = sturm(H)
        rows.append((u, C, h, H, nleft, ninside))

print("stripped all", len(rows), "constant remainders", [u for u,C,h,H,L,I in rows if not H],
      "nonconstant with negative real roots", sum(bool(L) for u,C,h,H,L,I in rows),
      flush=True)

base = {}
for u,C,h,H,L,I in rows:
    if not H:
        continue
    fs = factors(H, 1.2)
    if fs is None:
        base[u] = "trace factorization pending"
    elif fs != [(H, 1)]:
        base[u] = "trace factors"
        print("EXACT TRACE SPLIT", u, "cyclotomic orders", C,
              "trace factors (ascending coefficients, multiplicity)", fs, flush=True)
    elif I or local(H, True):
        base[u] = "irreducible"
    else:
        direct = factors(h, 2)
        base[u] = ("irreducible" if direct == [(h,1)] else
                   "base lift pending" if direct is None else "base lift split")
        if direct is not None and direct != [(h,1)]:
            print("EXACT BASE SPLIT", u, C, direct, flush=True)

stats = Counter()
pending, examples = [], {}
for u,C,h,H,L,I in sorted(rows, key=lambda row: (len(row[2]), row[0])):
    if not H:
        stats["part is 2"] += 1
        continue
    witness = None
    if L:
        method = "negative real root"
    else:
        witness = local(h)
        method = "finite nonsquare" if witness else "direct factorization"
    if method == "direct factorization":
        lift = [0]*(2*len(h)-1)
        lift[::2] = h
        fs = factors(lift, 6)
        if fs is None:
            method = "square lift pending"
        elif fs == [(lift,1)]:
            base[u] = "irreducible"
        else:
            print("EXACT SQUARE-LIFT FACTORIZATION", (u,2*u),
                  "C orders in Y", C, "h ascending", h, "lift factors ascending", fs, flush=True)
            method = "split"
    stats[base[u], method] += 1
    rec = (u, C, len(h)-1, L, I, witness)
    examples.setdefault((base[u], method), rec)
    if u == 255:
        print("seed (u,C orders,deg h,trace roots below -2,trace roots inside,witness)", rec)
    if base[u] != "irreducible" or method == "square lift pending":
        pending.append((u, C, len(h)-1, method, witness))
print("counts", dict(stats))
print("representatives", examples)
print("pending (u,C orders,deg h,lift test,witness)", pending)
print("seconds", round(time.monotonic()-start, 2))
```
