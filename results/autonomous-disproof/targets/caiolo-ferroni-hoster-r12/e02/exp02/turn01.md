```python
from itertools import product, permutations
from math import comb
from fractions import Fraction
from collections import Counter
import sympy as sp

N = [{1,2,3}, {3,4,5,6}, {6,7,8,9}, {2,5,8}]
c = tuple(map(len, N))
I = range(4)
masks = range(16)
outside = [tuple(i for i in I if not (s >> i) & 1) for s in masks]
union = [len(set().union(*(N[i] for i in I if (s >> i) & 1))) for s in masks]

def hall(f):
    return [union[s] + sum(f[i] for i in outside[s]) for s in masks]

# Code c[i] denotes a whole class. Every minimizing Hall set must include
# each whole class: including it costs at most c[i] slots and saves m[i]>c[i].
# Thus using c[i]+1 as its size gives exactly the same rank and minimizers.
flats = []
for f in product(*(range(v+1) for v in c)):
    a = tuple(c[i]+1 if f[i] == c[i] else f[i] for i in I)
    full = sum(1 << i for i in I if f[i] == c[i])
    vals = hall(a)
    r = min(vals)
    flat = all(not (s & ~full) for s in masks if vals[s] == r)
    assert flat == all(min(hall(tuple(v + (j == i) for j,v in enumerate(a)))) == r+1
                       for i in I if f[i] < c[i])
    if flat:
        flats.append((r,f))
flats.sort()
assert flats[0] == (0,(0,0,0,0)) and flats[-1] == (9,c)
print("Flat types by rank:", sorted(Counter(r for r,f in flats).items()))

up = []
for k,(r,f) in enumerate(flats):
    row = []
    for j in range(k+1,len(flats)):
        s,b = flats[j]
        if all(f[i] <= b[i] for i in I):
            assert s > r
            row.append((j,s-r,b))
    up.append(row)

def gamma(m):
    B = [[[comb(m[i]-a,b-a) if a <= b < c[i] else int(b == c[i])
           for b in range(c[i]+1)] for a in range(c[i]+1)] for i in I]
    lift = {}
    for k in reversed(range(len(flats))):
        r,f = flats[k]
        R = 9-r
        h = [0]*R + [(-1)**R]
        b0,b1,b2,b3 = (B[i][f[i]] for i in I)
        for j,d,(u,v,w,z) in up[k]:
            weight = b0[u]*b1[v]*b2[w]*b3[z]
            for p,coef in enumerate(lift[j,d]):
                h[p] += weight*coef
        if R:
            assert h.pop() == 0 and h == h[::-1]
        # Cache -A_fg h_g for each possible rank difference.
        for d in range(1,r+1):
            lift[k,d] = [(-1)**(d+1)*sum(h[max(0,p-d):p+1])
                         for p in range(len(h)+d)]
    rem = h.copy()
    g = []
    for i in range(5):
        g.append(rem[i])
        for j in range(9-2*i):
            rem[i+j] -= g[i]*comb(8-2*i,j)
    assert not any(rem) and g[0] > 0
    return tuple(g)

t = sp.symbols("t")
def sign(v):
    return 1 if v > 0 else -1 if v < 0 else 0

def variations(signs):
    a = [v for v in signs if v]
    return sum(u != v for u,v in zip(a,a[1:]))

def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)), gens=t, domain=sp.QQ)
    Q = P.sqf_part()
    chain = Q.sturm()
    left = tuple(sign(p.LC())*(-1)**p.degree() for p in chain)
    right = tuple(sign(p.eval(0)) for p in chain)
    return (P.degree(), Q.degree(), variations(left), variations(right)), left, right

results = []
for q in (2,4,16,256):
    group = []
    for e in permutations((1,2,3,4)):
        m = tuple(c[i] + q**e[i] for i in I)
        g = gamma(m)
        cert,left,right = sturm(g)
        D = 4*g[2]**2 - 9*g[1]*g[3]
        group.append((e,g,D,cert))
        if cert[2]-cert[3] < cert[1]:
            print("COUNTEREXAMPLE:", q,e,m,g,D,cert,left,right, flush=True)
        if q == 2 and e == (1,2,3,4):
            print("Reference case: m, gamma, D, Sturm signs:", m,g,D,left,right)
    results.extend(group)
    print("q =", q, "Sturm (degree,squarefree degree,V(-inf),V(0)):",
          dict(Counter(row[3] for row in group)))
    e,g,D,_ = min(group,key=lambda row:row[2])
    print("Minimum raw Newton margin:", D, "at", e)
    margins = [(Fraction(D,g[2]**2),e) for e,g,D,_ in group]
    print("Normalized margin extrema (floor(10000*D/g2^2), exponents):",
          [(10000*z.numerator//z.denominator,e) for z,e in (min(margins),max(margins))],
          flush=True)

# Look for a single short sign certificate covering all 96 quartics.
grid = {Fraction(-a,b) for a in range(1,33) for b in range(1,129)}
grid.update(Fraction(-1,2**k) for k in range(8,21))
def cleared(g,y):
    a,b = y.numerator,y.denominator
    return sum(g[k]*a**k*b**(4-k) for k in range(5))
pos,neg = [],[]
for y in sorted(grid):
    signs = {sign(cleared(row[1],y)) for row in results}
    if signs == {1}: pos.append(y)
    if signs == {-1}: neg.append(y)
def simplest(seq):
    return min(seq,key=lambda y:(abs(y.numerator)+y.denominator,y.denominator))
if neg and (middle := [y for y in pos if neg[0] < y < neg[-1]]):
    b = simplest(middle)
    a = simplest(y for y in neg if y < b)
    d = simplest(y for y in neg if y > b)
    print("Common separators:", str(a),str(b),str(d))
    print("Minimum sign-corrected cleared values:",
          [min(s*cleared(row[1],y) for row in results) for y,s in ((a,-1),(b,1),(d,-1))])
else:
    print("No common three separators found on grid.")
```
