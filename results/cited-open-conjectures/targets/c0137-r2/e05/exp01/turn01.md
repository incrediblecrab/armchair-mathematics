```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement
from math import gcd
from time import monotonic
import importlib.util
import signal
import sympy as s

x, y = s.symbols("x y")
phi = {a: int(s.totient(a)) for a in range(1, 31) if s.totient(a) <= 8}
coeff = {a: [(i[0], int(c)) for i, c in s.Poly(s.cyclotomic_poly(a, x), x).terms()]
         for a in phi}

def first_t(a, b, P, Q, B, A, r):
    # t=r+2k. A fixed prime divisor of either form forces its value.
    forced = set()
    for u, v in ((P+B*r, 2*B), (Q+A*r, 2*A)):
        h = gcd(u, v)
        if h > 1:
            if not s.isprime(h) or (h-u) % v:
                return None
            forced.add((h-u)//v)
    if len(forced) > 1 or (a*P == b*Q and a*B == b*A):
        return None
    for k in (forced if forced else range(10001)):
        if k < 0:
            continue
        t = r+2*k
        p, q = P+B*t, Q+A*t
        if s.isprime(p) and s.isprime(q) and a % p and b % q and a*p != b*q:
            return t
    if not forced:
        raise RuntimeError(("unresolved admissibility", a,b,P,Q,B,A,r))
    return None

jobs = []
linecounts = Counter()
for a, b in combinations_with_replacement(phi, 2):
    g = gcd(phi[a], phi[b])
    A, B = phi[a]//g, phi[b]//g
    for d in range(-8, 9, 2):
        if a == b and d < 0:
            continue
        for P in range(1, B+1):
            v = phi[a]*(P-1)-d
            if v % phi[b]:
                continue
            Q = 1+v//phi[b]
            if (P,B) == (Q,A):
                continue
            ts = [first_t(a,b,P,Q,B,A,r) for r in range(2)]
            linecounts[abs(d),sum(t is not None for t in ts)] += 1
            base = (a,b,P,Q,B,A,d)
            jobs.append((base,1,0,min((t for t in ts if t is not None),default=None)))
            for r,t in enumerate(ts):
                if t is not None:
                    jobs.append((base,2,r,t))
jobs.sort(key=lambda j: (abs(j[0][-1]), j[0], j[1], j[2]))
print("bases", list(phi), "flint", bool(importlib.util.find_spec("flint")))
print("line counts (absolute gap, number of admissible parities)", sorted(linecounts.items()))
print("jobs by gap", sorted(Counter(abs(j[0][-1]) for j in jobs).items()), flush=True)

def polynomial(base, h, r):
    a,b,P,Q,B,A,d = base
    terms = defaultdict(int)
    for i,c in coeff[a]:
        for j,e in coeff[b]:
            terms[h*B*i, (P+r*B)*i+j] += c*e
            terms[h*A*j, (Q+r*A)*j+i] += c*e
    terms = {k:c for k,c in terms.items() if c}
    lo = min(v for u,v in terms)
    bot = min(u for u,v in terms)
    return s.Poly.from_dict({(u-bot,v-lo):c for (u,v),c in terms.items()}, (y,x), domain=s.ZZ)

def factors(f):
    # Remove x-only factors before using a full-y-degree irreducible fiber.
    rows = defaultdict(dict)
    for (i,j), c in f.terms():
        rows[i][(j,)] = c
    content = s.Poly(0,x,domain=s.ZZ)
    for row in rows.values():
        content = content.gcd(s.Poly.from_dict(row,(x,),domain=s.ZZ))
        if content.degree() == 0:
            break
    ans = []
    if content.degree() > 0:
        f = f.exquo(s.Poly(content.as_expr(),y,x,domain=s.ZZ))
        ans.extend((s.Poly(c.as_expr(),y,x),e) for c,e in content.factor_list()[1])
    f = f.primitive()[1]
    if f.degree(y) == 1:
        return ans+[(f,1)], "linear"
    if f.degree(y) > 1:
        for u in (2,-2,3):
            v = f.eval(x,u)
            if v.degree() == f.degree(y) and v.is_irreducible:
                return ans+[(f,1)], "fiber"
    return ans+f.factor_list()[1], "factor_list"

def torsion(f):
    # A cyclotomic polynomial in a primitive Laurent monomial stays
    # cyclotomic up to scalars and monomials under every nonconstant power specialization.
    ts = f.terms()
    if len(ts) == 1:
        return True
    (u,v),_ = ts[0]
    (i,j),_ = ts[1]
    du,dv = i-u,j-v
    g = gcd(du,dv)
    du,dv = du//g,dv//g
    if any((i-u)*dv != (j-v)*du for (i,j),c in ts):
        return False
    table = {((i-u)//du if du else (j-v)//dv):c for (i,j),c in ts}
    low = min(table)
    w = s.Poly.from_dict({(k-low,):c for k,c in table.items()},(x,),domain=s.ZZ)
    if w.LC() < 0:
        w = -w
    return bool(w.is_cyclotomic)

class JobTimeout(Exception):
    pass
def alarm(*args):
    raise JobTimeout
signal.signal(signal.SIGALRM, alarm)

start = monotonic()
stats, methods = Counter(), Counter()
pending, splits = [], []
stop = len(jobs)
for idx,(base,h,r,t) in enumerate(jobs):
    if monotonic()-start > 248:
        stop = idx
        break
    signal.setitimer(signal.ITIMER_REAL, 4)
    try:
        f = polynomial(base,h,r)
        fac,how = factors(f)
        k = sum(e for w,e in fac if not torsion(w))
        stats[abs(base[-1]),h,k] += 1
        methods[how] += 1
        if k >= 2 and t is not None:
            splits.append((idx,base,h,r,t,[(w.as_expr(),e) for w,e in fac]))
            print("PROMISING", splits[-1], flush=True)
    except JobTimeout:
        pending.append(idx)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
print("completed", sum(stats.values()), "of", len(jobs), "first unattempted", stop,
      "timed out indices",pending, "methods",dict(methods))
print("counts (absolute gap, substitution power, non-torsion factors with multiplicity)",
      sorted(stats.items()), "promising",len(splits), flush=True)
```
