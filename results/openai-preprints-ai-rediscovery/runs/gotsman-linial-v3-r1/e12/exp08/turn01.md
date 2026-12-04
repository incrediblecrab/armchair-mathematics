```python
from fractions import Fraction as F
from collections import Counter
from math import comb

def seed(x):
    u = (x & 3).bit_count()
    v = (x >> 2).bit_count()
    return 3-u-3*v-comb(u,2)+u*v+2*comb(v,2)

assert all(seed(x) == seed(x ^ 31) for x in range(32))
# Quotient coordinates are the first four bits xor the fifth bit.
p = [seed(x) for x in range(16)]
g = [(t > 0) - (t < 0) for t in p]
s = sum(t != 0 for t in g)
odd = lambda a, v: (a & v).bit_count() % 2
walsh = {a: F(sum((-1)**odd(a,x)*p[x] for x in range(16)), 16)
         for a in range(16)}
A = [a for a in range(1,16) if walsh[a]]
print("nonconstant Walsh coefficients:", [(a,str(walsh[a])) for a in A])
w = {}
for v in range(1,16):
    e = sum(g[x] != 0 and g[x^v] == 0 for x in range(16))
    o = sum(g[x]*g[x^v] == -1 for x in range(16))
    w[v] = F(e+o, s+e)
    print(f"v={v:04b} 16rho={s} 16e={e} 16o={o} w={w[v]}")

def degree(cols):
    return max(sum(odd(a,v) for v in cols) for a in A)

orig = (1,2,4,8,15)
cal = sum(w[v] for v in orig)
assert cal == F(23,10) and degree(orig) == 2
print("original score",cal,"normalized squared",cal**2/(2**2*len(orig)))

def search(D):
    hits = {v: [j for j,a in enumerate(A) if odd(a,v)] for v in w}
    loads = [0]*len(A)
    counts = Counter()
    best = {}
    ties = Counter()
    def visit(cols, start, span, score):
        n = len(cols)
        if len(span) == 16:
            counts[n] += 1
            if n not in best or score > best[n][0]:
                best[n] = (score, cols)
                ties[n] = 1
            elif score == best[n][0]:
                ties[n] += 1
        for v in range(start,16):
            js = hits[v]
            if any(loads[j] == D for j in js):
                continue
            for j in js: loads[j] += 1
            visit(cols+(v,), v, span | {x^v for x in span}, score+w[v])
            for j in js: loads[j] -= 1
    visit((),1,{0},F(0))
    assert max(counts) <= 4*D
    print("D =",D,"full-rank multisets",sum(counts.values()))
    for n,(score,cols) in sorted(best.items()):
        r2 = score**2/(D**2*n)
        print(f" n={n} count={counts[n]} best={score} ties={ties[n]} "
              f"R^2={r2} witness={cols} actualDegree={degree(cols)}")
    nraw = max(best, key=lambda n: best[n][0])
    nnorm = max(best, key=lambda n: best[n][0]**2/n)
    print("max raw at n =",nraw,"max normalized at n =",nnorm)

search(2)
search(3)
```
