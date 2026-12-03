```python
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations_with_replacement
from math import gcd
import sympy as s

x = s.symbols("x")
deg = {a:int(s.totient(a)) for a in range(1,31) if s.totient(a) <= 8}
cy = {a:[(i,int(c)) for (i,),c in s.Poly(s.cyclotomic_poly(a,x),x).terms()]
      for a in deg}

def first_t(a,b,P,Q,B,A,r):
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
        raise ArithmeticError(("undecided prime admissibility",a,b,P,Q,B,A,r))
    return None

def edges(a,b,P,Q,B,A):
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
                                        (x,), domain=s.ZZ)
    # Row-wise monomial units do not affect nonzero roots or Laurent content.
    C = reduce(lambda f,g:f.gcd(g), polys.values()).primitive()[1]
    if C.LC() < 0:
        C = -C
    return C, polys[min(polys)].exquo(C), polys[max(polys)].exquo(C)

def mult(f):
    return tuple(e for g,e in f.sqf_list()[1] if g.degree() > 0)

def test():
    counts, cg, exceptions, examples = Counter(), Counter(), [], {}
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
                line = (a,b,P,Q,B,A,d)
                ts = [first_t(a,b,P,Q,B,A,r) for r in (0,1)]
                good = any(t is not None for t in ts)
                C,L,H = edges(a,b,P,Q,B,A)
                nc = [(f,e) for f,e in C.factor_list()[1] if not f.is_cyclotomic]
                cg[good, "noncyclotomic" if nc else "cyclotomic only" if C.degree() else "constant"] += 1
                le,he = mult(L), mult(H)
                if nc:
                    # Run 1 counted one non-torsion factor in the *whole* F.
                    # If that factor is x-only, y -> x^r z^k cannot split it.
                    typ = "noncyclotomic x-only factor"
                else:
                    typ = ("both" if 1 in le and 1 in he else "bottom" if 1 in le
                           else "top" if 1 in he else "neither")
                counts[good,abs(d),typ] += 1
                if good and typ not in examples:
                    examples[typ] = (line,ts,C.as_expr(),L.as_expr(),H.as_expr())
                if typ == "neither":
                    exceptions.append((line,ts,le,he,L.as_expr(),H.as_expr()))
    assert sum(counts.values()) == 1188
    print("x-only content by prime admissibility:",sorted(cg.items()))
    print("edge classification by admissibility and absolute gap:",sorted(counts.items()))
    print("admissible examples (line, first t by parity, content, bottom, top):",examples)
    active = [e for e in exceptions if any(t is not None for t in e[1])]
    print("neither edge simple:",len(exceptions),"including admissible:",len(active))
    print("admissible exceptions by joint multiplicity gcd:",
          sorted(Counter(reduce(gcd,e[2]+e[3],0) for e in active).items()))
    print("first 30 admissible exceptions:",active[:30])

test()
```
