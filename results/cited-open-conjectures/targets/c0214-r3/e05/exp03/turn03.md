```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, factorial, lcm
import sympy as S

def ratio(c, e, ell, s):
    h = c + e
    if not ell:
        return 2*(e+1), h+2
    if s == 1:
        return (e+1)*(3*c+e+5), (h+2)*(h+3)
    assert s == 2
    return ((e+1)*(2*c*c+5*c*e+16*c+e*e+10*e+20),
            (h+2)*(h+3)*(h+4))

# Simplify the full-shape formula in all boundary cases.
m = S.symbols("m", integer=True, positive=True)
for B, G, ell in product(range(2), repeat=3):
    c, e = m+B, m-1
    n, d = ratio(c, e, ell, 1+G)
    beta_ratio = S.factorial(c)*S.factorial(e)*S.factorial(2*m+1)/(
        S.factorial(c+e+1)*S.factorial(m)**2)
    assert S.simplify(beta_ratio*n/d - (2-B+ell*(B-G)/(4*m+6))) == 0
print("Full-shape identity: L / Beta(m+1,m+1) = 2-B+ell*(B-G)/(4m+6).")

# Independently test the determinant prediction on EVERY subinterval of the
# six m=6 shapes, not just on the six original shapes.
def audit(m, a, b):
    r = 2*m
    cells = [(i,j) for i in range(1,m+2) for j in range(i,r+2)
             if i+j in (r,r+1) or (i+j == r-1 and i%2 == a)
             or (i+j == r+2 and (i%3 == b or i == j))]
    d = len(cells)
    D = lcm(*range(1,d+1))
    bits = {cell:1<<v for v,cell in enumerate(cells)}
    ideals = [0]
    for v,(i,j) in enumerate(cells):
        pred = bits.get((i-1,j),0) | bits.get((i,j-1),0)
        ideals += [x | 1<<v for x in ideals if x & pred == pred]
    lookup = set(ideals)
    incoming = {x:[(v,x ^ (1<<v)) for v in range(d) if x & (1<<v)
                   and (x ^ (1<<v)) in lookup] for x in ideals}

    @lru_cache(None)
    def predicted(mask):
        rows = {}
        for v,(i,j) in enumerate(cells):
            if mask & (1<<v):
                rows.setdefault(i,[]).append(j)
        p, q = min(rows), max(rows)
        if any(i+1 not in rows or not set(rows[i]).intersection(rows[i+1])
               for i in rows if i < q):
            return "disconnected", 0
        if sum(js[0] == i for i,js in rows.items()) < 2:
            c, e = rows[p][-1]-rows[q][0], q-p
            L = Fraction(factorial(c)*factorial(e), factorial(c+e+1))
            kind = "ordinary"
        else:
            assert q == m+1 and rows[q] == [q] and rows[m][0] == m
            c, e = rows[p][-1]-m, m-p
            ell = int(e > 0 and rows[m-1][0] == m)
            s = rows[m][-1]-m
            assert c >= s >= 1 and e >= ell
            if ell and e >= 2:
                assert rows[m-2][0] >= m+2
            n, den = ratio(c,e,ell,s)
            L = Fraction(factorial(c)*factorial(e)*n, factorial(c+e+1)*den)
            kind = f"two diagonals, ell={ell},s={s}"
        scaled = D*L
        assert scaled.denominator == 1
        return kind, scaled.numerator

    counts = Counter()
    for lo in ideals[:-1]:
        states = [x for x in ideals if x & lo == lo]
        index = {x:i for i,x in enumerate(states)}
        edges = [[] for _ in range(d)]
        for j,x in enumerate(states[1:],1):
            for v,y in incoming[x]:
                if y in index:
                    edges[v].append((index[y],j))
        strict = [1]+[0]*(len(states)-1)
        log_scaled = [0]*len(states)
        for k in range(1,d-lo.bit_count()+1):
            zeta = strict[:]
            # Every inclusion has exactly one chain adding its cells in
            # row-major order. This computes the weak-inclusion transform.
            for layer in edges:
                for i,j in layer:
                    zeta[j] += zeta[i]
            strict = [y-x for x,y in zip(strict,zeta)]
            w = (1 if k%2 else -1)*(D//k)
            log_scaled = [x+w*y for x,y in zip(log_scaled,strict)]
        for j,hi in enumerate(states[1:],1):
            kind, want = predicted(hi ^ lo)
            assert want == log_scaled[j], (m,a,b,lo,hi,want,log_scaled[j])
            counts[kind] += 1
    return counts

total = Counter()
for a,b in product(range(2),range(3)):
    counts = audit(6,a,b)
    total.update(counts)
    print((6,a,b), "proper subintervals checked:", sum(counts.values()), flush=True)
print("All exact log entries agreed:", sum(total.values()), dict(sorted(total.items())))
```
