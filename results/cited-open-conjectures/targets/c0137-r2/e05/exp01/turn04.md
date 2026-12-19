```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement
from math import gcd
from time import monotonic
import sympy as s

x = s.symbols("x")
deg = {a:int(s.totient(a)) for a in range(1,31) if s.totient(a) <= 8}

def first(a,b,P,Q,B,A,r):
    fixed = set()
    for u,v in ((P+B*r,2*B),(Q+A*r,2*A)):
        h = gcd(u,v)
        if h > 1:
            if not s.isprime(h) or (h-u)%v:
                return None
            fixed.add((h-u)//v)
    if len(fixed)>1 or (a*P == b*Q and a*B == b*A):
        return None
    for k in (fixed if fixed else range(10001)):
        if k >= 0:
            t = r+2*k
            p,q = P+B*t,Q+A*t
            if s.isprime(p) and s.isprime(q) and a%p and b%q and a*p != b*q:
                return t
    if not fixed:
        raise ArithmeticError(("unresolved",a,b,P,Q,B,A,r))
    return None

pairs = defaultdict(list)
for a,b in combinations_with_replacement(deg,2):
    g = gcd(deg[a],deg[b])
    A,B = deg[a]//g,deg[b]//g
    for d in range(-8,9,2):
        if a == b and d < 0:
            continue
        for P in range(1,B+1):
            v = deg[a]*(P-1)-d
            if v % deg[b]:
                continue
            Q = 1+v//deg[b]
            if (P,B) == (Q,A):
                continue
            for r in range(2):
                t = first(a,b,P,Q,B,A,r)
                if t is not None:
                    pair = tuple(sorted((a*(P+B*t),b*(Q+A*t))))
                    pairs[pair].append((a,b,P,Q,B,A,d,r,t))
assert sum(map(len,pairs.values())) == 786

@cache
def cyclo(n):
    return s.Poly(s.cyclotomic_poly(n,x),x,domain=s.ZZ)

@cache
def order(f):
    # phi(j) >= sqrt(j/2).
    D = f.degree()
    return next(j for j in range(1,2*D*D+1) if s.totient(j)==D and cyclo(j)==f)

start = monotonic()
stats, outside, candidates = Counter(), [], []
records = []
for n,m in sorted(pairs):
    S = cyclo(n)+cyclo(m)
    content, fs = S.factor_list()
    prod = s.Poly(content,x,domain=s.ZZ)
    cpart, others = [], []
    for f,e in fs:
        prod *= f**e
        if f.is_cyclotomic:
            cpart.append((order(f),e))
        else:
            others.append((f,e))
    assert prod == S
    kind = ("one" if sum(e for f,e in others)==1 else
            "2" if not others and content==2 else "counterexample")
    if kind == "counterexample":
        candidates.append((n,m,pairs[n,m],content,cpart,[(f.as_expr(),e) for f,e in others]))
    stats[abs(cyclo(n).degree()-cyclo(m).degree()),kind] += 1
    rec = (n,m,pairs[n,m][0],int(content),sorted(cpart),[(f.degree(),e) for f,e in others])
    records.append(rec)
    if m>500:
        outside.append(rec)
print("distinct original sums",len(pairs),"; counts by (gap, residual type)",sorted(stats.items()))
print("with a nontrivial cyclotomic part",sum(bool(v[4]) for v in records),
      "; with repeated cyclotomic factors",sum(any(e>1 for j,e in v[4]) for v in records))
print("max index",max(m for n,m in pairs),"; max degree",max((cyclo(n)+cyclo(m)).degree() for n,m in pairs))
print("outside the paper's box",len(outside),"; largest examples",sorted(outside,key=lambda v:-v[1])[:8])
print("candidates:",candidates)
print("elapsed",round(monotonic()-start,2),flush=True)
```
