```python
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations_with_replacement
from math import gcd
import sympy as s

# Test whether the same shared-split search can be closed for EVERY
# congruence t = r mod k, not just k=2, on the previously factored lines.
# A simple nonzero root of a primitive edge coefficient gives a place
# where x is a unit and y has order +1 (bottom) or -1 (top).
x = s.symbols("x")
deg = {a: int(s.totient(a)) for a in range(1,31) if s.totient(a) <= 8}
cy = {a: [(i, int(c)) for (i,),c in s.Poly(s.cyclotomic_poly(a,x),x).terms()]
      for a in deg}

def edge_data(a,b,P,Q,B,A):
    rows = defaultdict(Counter)
    for i,c in cy[a]:
        for j,e in cy[b]:
            rows[B*i][P*i+j] += c*e
            rows[A*j][Q*j+i] += c*e
    polys = {}
    for u,row in rows.items():
        row = {v:c for v,c in row.items() if c}
        if row:
            lo = min(row)
            polys[u] = s.Poly.from_dict({(v-lo,):c for v,c in row.items()},
                                        (x,),domain=s.ZZ)
    # Removing a separate power of x per row is valid for this content
    # and edge calculation in Q[x,x^-1]; it does not change nonzero roots.
    content = reduce(lambda f,g:f.gcd(g), polys.values()).primitive()[1]
    if content.LC() < 0:
        content = -content
    assert min(polys) == 0 and max(polys) == deg[a]*B
    left, right = (polys[u].exquo(content) for u in (0,max(polys)))
    return content,left,right

def multiplicities(f):
    return tuple(e for g,e in f.sqf_list()[1] if g.degree() > 0)

def admissible(a,b,P,Q,B,A,r):
    fixed = set()
    for u,v in ((P+B*r,2*B),(Q+A*r,2*A)):
        h = gcd(u,v)
        if h != 1:
            if not s.isprime(h) or (h-u)%v:
                return False
            fixed.add((h-u)//v)
    if len(fixed)>1 or (a*P == b*Q and a*B == b*A):
        return False
    for k in (fixed if fixed else range(10001)):
        if k >= 0:
            t = r+2*k
            p,q = P+B*t,Q+A*t
            if s.isprime(p) and s.isprime(q) and a%p and b%q and a*p != b*q:
                return True
    assert fixed, ("undecided prime admissibility",a,b,P,Q,B,A,r)
    return False

counts, edgecounts, contents = Counter(), Counter(), Counter()
exceptional, examples = [], {}
for a,b in combinations_with_replacement(deg,2):
    g = gcd(deg[a],deg[b])
    A,B = deg[a]//g,deg[b]//g
    for d in range(-8,9,2):
        if a == b and d < 0:
            continue
        for P in range(1,B+1):
            v = deg[a]*(P-1)-d
            if v%deg[b]:
                continue
            Q = 1+v//deg[b]
            if (P,B) == (Q,A):
                continue
            line = (a,b,P,Q,B,A,d)
            good = any(admissible(a,b,P,Q,B,A,r) for r in (0,1))
            C,L,H = edge_data(a,b,P,Q,B,A)
            assert all(f.is_cyclotomic for f,e in C.factor_list()[1]), (line,C)
            contents[C.degree()>0] += 1
            le,he = multiplicities(L),multiplicities(H)
            typ = ("both" if 1 in le and 1 in he else "bottom" if 1 in le
                   else "top" if 1 in he else "neither")
            counts[abs(d),typ] += 1
            edgecounts[good,typ] += 1
            if typ not in examples:
                examples[typ] = (line,C.as_expr(),L.as_expr(),H.as_expr())
            if typ == "neither":
                exceptional.append((line,good,le,he,reduce(gcd,le+he,0)))
assert sum(counts.values()) == 1188
print("lines by absolute gap and simple edge",sorted(counts.items()))
print("lines by prime admissibility and simple edge",sorted(edgecounts.items()))
print("x-only content nonconstant?",dict(contents),"; all its factors cyclotomic")
print("examples (line=(a,b,P,Q,B,A,signed_gap), content, bottom, top), up to Laurent units:",examples)
print("lines with neither simple edge:",len(exceptional))
print("their joint edge-multiplicity gcds:",sorted(Counter(e[-1] for e in exceptional).items()))
print("first 30 such lines (line,admissible,bottom multiplicities,top multiplicities,gcd):",exceptional[:30])
```
