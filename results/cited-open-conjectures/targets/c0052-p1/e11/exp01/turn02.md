```python
from collections import Counter
from functools import cache
from math import gcd
import sympy as sp

t = sp.Symbol("t")

@cache
def words(n):
    if n == 0:
        return ((),)
    return tuple(w + (r,) for r in (1, 2) if r <= n for w in words(n-r))

@cache
def subst(e, r):
    out = Counter()
    for j in range(3):
        h = list(e)
        if r == 1 and e[j]:
            h = [x+1 for x in e]
            h[j] -= 2
            out[tuple(h)] += e[j]
        if r == 2:
            k, l = (j+1)%3, (j+2)%3
            v = e[k] + e[l] + e[k]*e[l]
            if v:
                h[j] += 2
                out[tuple(h)] += v
            if e[j] >= 2:
                h = [x+2 for x in e]
                h[j] -= 4
                out[tuple(h)] += e[j]*(e[j]-1)//2
    return tuple(out.items())

def split(s, r):
    out = [Counter() for _ in range(r+1)]
    for (p,a,b,c), m in s.items():
        for h,v in subst((a,b,c), r):
            out[0][(p,*h)] += m*v
        if r == 1:
            out[1][(1-p,a,b+1,c)] += m
        else:
            for (i,j,k),v in subst((a,b,c), 1):
                out[1][(1-p,i,j+1,k)] += m*v
            out[1][(1-p,a+1,b,c+1)] += m
            out[2][(p,a,b+2,c)] += m
    return out

@cache
def state(w):
    if not w:
        return Counter({(0,0,0,0): 1})
    return sum(split(state(w[:-1]), w[-1]), Counter())

def slice_rows(s):
    out = {}
    for (p,a,b,c),m in s.items():
        out.setdefault(((a+1-p)//2,p), Counter())[b//2] += m
    return {k:tuple(h[j] for j in range(max(h)+1)) for k,h in out.items()}

def add(rows):
    return tuple(sum(c[j] for c in rows if j < len(c))
                 for j in range(max(map(len,rows), default=0)))

def primitive(c):
    return tuple(v//gcd(*c) for v in c) if c else ()

@cache
def poly(c):
    return sp.Poly.from_list(c[::-1], t, domain=sp.ZZ)

@cache
def sturm_real(c):
    f = poly(c)
    total = 0
    for h,m in f.sqf_list()[1]:
        seq = h.to_field().sturm()
        signs = [1 if g.LC() > 0 else -1 for g in seq]
        neg = [s*(-1)**g.degree() for s,g in zip(signs,seq)]
        def var(L):
            return sum(a != b for a,b in zip(L,L[1:]))
        total += m*(var(neg)-var(signs))
    return total

def ordered_roots(polys):
    unique = list(dict.fromkeys(primitive(c) for c in polys if len(c)>1))
    ranks = {():[], (1,):[]}
    ranks.update((c,[]) for c in unique)
    intervals = sp.intervals([poly(c) for c in unique], strict=True) if unique else []
    for rank,(interval,mults) in enumerate(intervals):
        for j,m in mults.items():
            ranks[unique[j]].extend([rank]*m)
    for c in unique:
        assert len(ranks[c]) == sturm_real(c)
    return ranks, [ab for ab,_ in intervals]

def common(rows, ranks):
    rows = [c for c in rows if c]
    if not rows:
        return True
    D = max(map(len,rows))-1
    R = []
    for c in rows:
        rr = ranks[primitive(c)]
        if len(rr) != len(c)-1 or D-len(rr)>1:
            return False
        # A lower-degree polynomial is the limit with one root at -infinity.
        R.append([-1]*(D-len(rr)) + rr)
    return all(max(a[j] for a in R) <= min(a[j+1] for a in R)
               for j in range(D-1))

def alternates(a,b,strict=False):
    if len(a) not in (len(b),len(b)+1):
        return False
    le = (lambda x,y:x<y) if strict else (lambda x,y:x<=y)
    return (all(le(x,y) for x,y in zip(a,b))
            and all(le(y,x) for y,x in zip(b,a[1:])))

counts, orientation, first = Counter(), Counter(), {}
for n in range(1,11):
    for w in words(n):
        cases = [slice_rows(s) for s in split(state(w[:-1]),w[-1])]
        for i in sorted({i for s in cases for i,p in s}):
            E,O = ([s.get((i,p),()) for s in cases] for p in (0,1))
            each = [add(pair) for pair in zip(E,O)]
            even, odd = add(E), add(O)
            full = add([even,odd])
            ranks, intervals = ordered_roots(E+O+each+[even,odd,full])
            def witness(kind,rows):
                counts[kind,"failed"] += 1
                if kind not in first:
                    first[kind] = (w,i)
                    used = sorted({j for c in rows if c for j in ranks[primitive(c)]})
                    print("FIRST FAILURE:", kind, "word", w, "i", i,
                          "\n  coefficients ascending:", rows,
                          "\n  root ranks:", [ranks[primitive(c)] if c else None for c in rows],
                          "\n  isolating intervals:", [(j,intervals[j]) for j in used],
                          "\n  output even, odd, full:", even,odd,full,
                          "\n  full Sturm count/degree:", sturm_real(primitive(full)),len(full)-1,
                          flush=True)
            if w[-1] == 2:
                for kind,rows in [("even cases",E),("odd cases",O),
                                  ("case totals",each),("six marked cases",E+O)]:
                    if sum(bool(c) for c in rows) >= 2:
                        counts[kind,"tested"] += 1
                        if not common(rows,ranks):
                            witness(kind,rows)
            if even and odd:
                counts["output pair","tested"] += 1
                a,b = ranks[primitive(even)], ranks[primitive(odd)]
                real = len(a)==len(even)-1 and len(b)==len(odd)-1
                eo,oe = alternates(a,b),alternates(b,a)
                if not real or not (eo or oe):
                    witness("output pair",[even,odd])
                elif a or b:
                    orient = "both" if eo and oe else "even first" if eo else "odd first"
                    strict = alternates(a,b,True) or alternates(b,a,True)
                    orientation[n%2,orient,"strict" if strict else "weak only"] += 1
            counts["full","tested"] += 1
            counts["full","real roots with multiplicity"] += sturm_real(primitive(full))
            if sturm_real(primitive(full)) != len(full)-1:
                witness("full",[full])
    print("finished N =",n,flush=True)
print("Counts:",sorted(counts.items()))
print("Nonconstant output pair orientations by N mod 2:",sorted(orientation.items()))
```
