```python
from fractions import Fraction
from itertools import accumulate
from math import comb, factorial

def lattice(cells):
    cells = sorted(cells)
    bit = {p: 1 << i for i, p in enumerate(cells)}
    ideals = [0]
    for i, j in cells:
        pred = bit.get((i-1, j), 0) | bit.get((i, j-1), 0)
        ideals += [m | bit[i, j] for m in ideals if m & pred == pred]
    index = {m: i for i, m in enumerate(ideals)}
    edges = [[(i, index[m ^ b]) for i, m in enumerate(ideals)
              if m & b == 0 and m ^ b in index] for b in bit.values()]
    return ideals, bit, edges

def step(v, edges, backward=False):
    v = v.copy()
    # Between nested ideals there is exactly one path adding the difference
    # in row-major order. Reversing this transform sums over supersets.
    if backward:
        for group in reversed(edges):
            for i, j in group:
                v[i] += v[j]
    else:
        for group in edges:
            for i, j in group:
                v[j] += v[i]
    return v

def marked(cells, mark, limit, expected_ideals):
    ideals, bit, edges = lattice(cells)
    assert len(ideals) == expected_ideals
    n = len(ideals)
    f = [[1] + [0]*(n-1)]
    g = [[0]*(n-1) + [1]]
    for _ in range(limit):
        f.append(step(f[-1], edges))
        g.append(step(g[-1], edges, True))
    marked_ids = [i for i, m in enumerate(ideals) if m & bit[mark]]
    out = [[]]
    for t in range(1, limit+1):
        # The ideal of cells with entries <= k is uniquely determined.
        cum = [0] + [sum(f[k][i]*g[t-k][i] for i in marked_ids)
                     for k in range(1, t+1)]
        assert cum[-1] == f[t][-1] == g[t][0]
        row = [b-a for a, b in zip(cum, cum[1:])]
        assert min(row) >= 0
        out.append(row)
    return out

def coefficients(values):
    d = len(values)-1
    den = factorial(d)
    a = [0]*(d+1)
    fall = [1]
    dif = values[:]
    for k in range(d+1):
        scale = (den // factorial(k))*dif[0]
        for j, v in enumerate(fall):
            a[j] += scale*v
        fall = [u-k*v for u, v in zip([0]+fall, fall+[0])]
        dif = [v-u for u, v in zip(dif, dif[1:])]
    return a, den

pairs = [(r, w) for r in range(2, 6) for w in range(2, 6) if r != w]
sizes = range(3, 8)
rect = {(r,w): marked([(i,j) for i in range(r) for j in range(w)],
                      (r-1,0), r*w+28+1, comb(r+w,r)) for r,w in pairs}
stair = {s: marked([(i,j) for i in range(s) for j in range(i,s)],
                   (0,s-1), 20+s*(s+1)//2+1, 2**s) for s in sizes}
results = {}
for r,w in pairs:
    for s in sizes:
        d = r*w+s*(s+1)//2
        vals = [0]
        for t in range(1,d+2):
            A, B = rect[r,w][t], stair[s][t]
            vals.append(sum(a*b for a,b in zip(accumulate(A), B)))
        a, den = coefficients(vals[:-1])
        assert a[0] == 0 and a[-1] > 0
        assert sum(a[j]*(d+1)**j for j in range(d+1)) == den*vals[-1]
        linear = sum(Fraction((-1)**(k-1)*comb(d,k)*vals[k], k)
                     for k in range(1,d+1))
        assert linear == Fraction(a[1],den)
        results[r,w,s] = (d, vals, a, den, linear)

all_terms = [v for _,_,a,_,_ in results.values() for v in a[1:]]
print("Shapes:", len(results), "nonconstant coefficients (+,0,-):",
      (sum(v>0 for v in all_terms), all_terms.count(0), sum(v<0 for v in all_terms)))
for s in sizes:
    row = [(rec[4],p) for p,rec in results.items() if p[2] == s]
    print("s =",s,"linear min and max:",min(row),max(row))
print("Rectangle pairs with linear coefficient strictly decreasing at every s step:",
      sum(all(results[r,w,s][4] > results[r,w,s+1][4] for s in range(3,7))
          for r,w in pairs), "of",len(pairs))

hits = [p for p,(_,_,a,_,_) in results.items() if min(a)<0]
p = min(hits, key=lambda p:(results[p][0],p)) if hits else (2,3,3)
r,w,s = p
c = r+s
lam = tuple(range(c+w-1,s+w-1,-1))+tuple(range(s,0,-1))
mu = tuple(range(c-1,s-1,-1))
cells = [(i,j) for i,length in enumerate(lam,1)
         for j in range(i+(mu[i-1] if i<=len(mu) else 0), i+length)]
d,vals,a,den,lin = results[p]
assert len(cells) == d
ideals, _, edges = lattice(cells)
v = [1]+[0]*(len(ideals)-1)
for t in range(1,d+2):
    v = step(v, edges)
    assert v[-1] == vals[t]
print("Negative shapes:",len(hits))
print("Whole-shape cross-checked example:",p,"lambda",lam,"mu",mu,"d",d)
print("Omega(0..d):",vals[:-1])
print("Linear:",lin,"excluded linear:",-lin)
print("Negative terms:",[(j,str(Fraction(v,den))) for j,v in enumerate(a) if v<0])
if not hits:
    import sympy as sp
    t = sp.symbols("t")
    print("Example polynomial:",sp.factor(sum(v*t**j for j,v in enumerate(a))/den))
```
