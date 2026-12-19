```python
from collections import Counter
from functools import cache
from itertools import accumulate
from operator import add, sub
from time import monotonic

def plus(a, b):
    if len(a) < len(b):
        a, b = b, a
    return list(map(add, a, b)) + a[len(b):]

def bracket(a, w):
    assert w >= 1
    if w == 1:
        return a
    s = list(accumulate(a))
    return list(map(sub, s + [s[-1]]*(w-1), [0]*w + s))

def corners(s):
    return [i for i, x in enumerate(s) if x > (s[i+1] if i+1 < len(s) else 0)]

def remove(s, r):
    return tuple(x for x in s[:r] + (s[r]-1,) + s[r+1:] if x)

@cache
def row(target, k):
    # Normalized integral row coordinate, using the supplied row theorem.
    n = sum(target)
    @cache
    def dp(s, r):
        if sum(s) == 1:
            return [1]
        u = remove(s, r)
        c = s[r]
        e = n - sum(u)
        a = sum(x >= c-1 for x in u[r:]) if c > 1 else 0
        out = []
        for p in corners(u):
            z = dp(u, p)
            if c > 1:
                z = bracket(z, a + k*e*(u[p] == c-1))
            if p < r:
                z = [0]*(k*e) + z
            out = plus(out, z)
        return out
    out = []
    for r in corners(target):
        out = plus(out, dp(target, r))
    dp.cache_clear()
    for mult in Counter(target).values():
        for j in range(2, mult+1):
            out = bracket(out, j)
    return out

# A Counter represents prod_e (1-t^e)^counter[e], allowing negative powers.
def factors(*items):
    out = Counter()
    for sign, f in items:
        for e, v in f.items():
            out[e] += sign*v
    return Counter({e:v for e,v in out.items() if v})

def hooks(s, k):
    out = Counter()
    for r, x in enumerate(s):
        for c in range(1, x+1):
            h = k*(x-c) + sum(y >= c for y in s[r+1:]) + 1
            out[h] += 1
            out[1] -= 1
    return out

def bcell(s, r, c, k):
    a, l = s[r]-c, sum(y >= c for y in s[r+1:])
    if k is None:  # Macdonald first parameter zero
        return Counter({l+1:1}) if a == 0 else Counter()
    return factors((1, {k*a+l+1:1}), (-1, {k*(a+1)+l:1}))

def strip(outer, inner, k, vertical=False):
    changed_rows = set()
    changed_cols = set()
    for r, x in enumerate(outer):
        y = inner[r] if r < len(inner) else 0
        if x != y:
            changed_rows.add(r)
            changed_cols.update(range(y+1, x+1))
    out = Counter()
    for r, x in enumerate(inner):
        for c in range(1, x+1):
            if vertical:
                if c in changed_cols and r not in changed_rows:
                    out.update(bcell(outer,r,c,k))
                    out.subtract(bcell(inner,r,c,k))
            elif r in changed_rows and c not in changed_cols:
                out.update(bcell(inner,r,c,k))
                out.subtract(bcell(outer,r,c,k))
    return out

def times_binomial(a, e):
    if e >= len(a):
        return a + [0]*(e-len(a)) + [-x for x in a]
    return a[:e] + list(map(sub, a[e:], a)) + [-x for x in a[-e:]]

def polynomial(terms):
    den = Counter()
    for _, _, f in terms:
        for e, v in f.items():
            den[e] = max(den[e], -v)
    out = []
    for sign, z, f in terms:
        num = factors((1,den),(1,f))
        for e, v in sorted(num.items()):
            assert v >= 0
            for _ in range(v):
                z = times_binomial(z,e)
        out = plus(out, z if sign == 1 else [-x for x in z])
    while out and not out[-1]:
        out.pop()
    for e, v in sorted(den.items(), reverse=True):
        for _ in range(v):
            if not out:
                break
            for i in range(e,len(out)):
                out[i] += out[i-e]
            assert len(out) > e and not any(out[-e:]), ("inexact division", e)
            del out[-e:]
    return out

def coordinate(L, B, delta, k):
    lam = (L,B)
    H = hooks(lam,k)
    def ratio(s):
        return factors((1,H),(-1,hooks((s,),k)))
    A = strip(lam,(B+1,),k)
    E = strip(lam,(B,1),k)
    v = strip((B,1),(B,),k,True)
    EV = factors((1,E),(-1,v))
    Rd = row(delta,k)
    terms = [(1,Rd,factors((1,ratio(B+1)),(1,A))),
             (-1,Rd,factors((1,ratio(B+1)),(1,EV)))]
    for r in corners(delta):
        tau = remove(delta,r)
        Rt = row(tau,k)
        w = strip(delta,tau,None,True)
        h = strip((L,)+tau,delta,None)
        terms.extend([(1,Rt,factors((1,ratio(B)),(1,EV),(1,w))),
                      (-1,Rt,factors((1,ratio(B)),(1,h)))])
    return polynomial(terms)

def scan(name, jobs):
    totals = Counter()
    lows, ends, lead = set(), set(), set()
    for m,L,B,delta,k in jobs:
        z = coordinate(L,B,delta,k)
        mu = (L-1,)+delta
        U = k*(L*(L-1)//2+B*(B-1)//2) + sum(i*x for i,x in enumerate(mu))
        lo = next(i for i,x in enumerate(z) if x)
        bad = next(((i,x) for i,x in enumerate(z) if x < 0),None)
        if bad:
            print("CANDIDATE", (L,B), mu, k, bad, flush=True)
            return False
        totals["polys"] += 1
        totals["positive"] += sum(x > 0 for x in z)
        totals["zero_0_to_U"] += U+1-sum(x != 0 for x in z)
        totals["internal_zeros"] += z[lo:].count(0)
        totals["U_misses"] += len(z)-1 != U
        lows.add((lo//k,lo%k,m))
        ends.add(z[-1])
        lead.add(z[lo])
        if m == (4 if name == "mm1" else 3) and L == B+1:
            mid = (lo+len(z)-1)//2
            print(name,(L,B),mu,"k",k,"support bounds",lo,len(z)-1,
                  "leading",z[lo],"midpoint",mid,z[mid],"top",z[-1],flush=True)
    print(name,dict(totals),"low=(quotient,remainder,m)",sorted(lows),
          "bottom coefficients",sorted(lead),"top coefficients",sorted(ends),
          "elapsed",round(monotonic()-start,1),flush=True)
    row.cache_clear()
    return True

start = monotonic()
for name, jobs in [
    ("mmm", ((m,L,3*m-1,(m,m,m),k) for m in range(3,9)
             for L in (3*m,3*m+1) for k in (m,2*m+1))),
    ("three-corner", ((m,L,3*m-1,(m+1,m,m-1),k) for m in range(3,8)
                      for L in (3*m,3*m+1) for k in (m,2*m+1))),
    ("mm1", ((m,2*m+1,2*m,(m,m,1),k) for m in range(4,13)
             for k in (2,m-1,m,m+1,2*m+1)))]:
    if not scan(name,jobs):
        break
```
