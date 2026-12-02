```python
from itertools import product
from math import comb, prod
from collections import Counter
import sympy as sp

slots = ("123", "145", "246", "356", "124")
S = [set(map(int, s)) for s in slots]
hall = []
for m in range(32):
    union = set().union(*(S[i] for i in range(5) if m >> i & 1))
    hall.append((len(union), tuple(i for i in range(5) if not (m >> i & 1))))

states = list(product(range(4), repeat=5))
rank = {f: min(k + sum(f[i] for i in outside) for k, outside in hall)
        for f in states}

def matching_rank(f):
    masks = {0}
    for i, n in enumerate(f):
        for _ in range(n):
            masks |= {m | (1 << s) for m in masks for s in S[i] if not m >> s & 1}
    return max(m.bit_count() for m in masks)

assert all(matching_rank(f) == rank[f] for f in states)
flats = sorted((f for f in states if all(
    rank[f[:i] + (f[i]+1,) + f[i+1:]] > rank[f] for i in range(5) if f[i] < 3
)), key=lambda f: (rank[f], f))
r = [rank[f] for f in flats]
assert r.count(0) == r.count(6) == 1
print("Flat occupancy profiles by rank:", [r.count(i) for i in range(7)])

down = []
for i, f in enumerate(flats):
    down.append([(j, tuple((k,f[k],g[k]) for k in range(5) if 0 < g[k] < f[k]))
                 for j,g in enumerate(flats[:i]) if all(x <= y for x,y in zip(g,f))])

def gamma(a,b,c,check=False):
    sizes = (a,a,a,b,c)
    choose = {(k,h,l):comb(n if h == 3 else h,l) for k,n in enumerate(sizes)
              for h in range(1,4) for l in range(1,h)}
    edges = [[(j,prod(choose[t] for t in factors)) for j,factors in row] for row in down]
    flags = []
    for i,row in enumerate(edges):
        f = [0]*(1 << max(0,r[i]-1))
        f[0] = 1
        for j,w in row:
            if r[j]:
                bit = 1 << (r[j]-1)
                for m,n in enumerate(flags[j]):
                    f[bit | m] += w*n
        flags.append(f)
    h = flags[-1][:]
    for k in range(5):
        for m in range(32):
            if m >> k & 1:
                h[m] -= h[m ^ (1 << k)]
    g = tuple(sum(h[31 ^ s] for s in range(16)
                  if not (s & (s << 1)) and s.bit_count() == k) for k in range(3))
    if check:
        # Independently compute the bottom row of A^{-1} and multiply by T.
        for x in (-3,-2,-1,0,1,2,3):
            A = [(-1)**d * sum(x**l for l in range(d+1)) for d in range(7)]
            inv = [1]
            for i,row in enumerate(edges[1:],1):
                inv.append(-sum(w*inv[j]*A[r[i]-r[j]] for j,w in row))
            H = inv[-1] + sum(w*inv[j]*(-x)**(6-r[j]) for j,w in edges[-1])
            assert H == sum(g[k]*x**k*(1+x)**(5-2*k) for k in range(3))
        print("Control", (a,b,c), "labeled flats by rank",
              [1]+[flags[-1][1 << k] for k in range(5)]+[1],
              "gamma",g,"D",g[1]**2-4*g[0]*g[2])
    return g

dims = (7,3,3)
box = list(product(*(range(n) for n in dims)))
grid = {p:gamma(*(i+3 for i in p), check=p==(0,0,0)) for p in box}
coeff = grid
for d,n in enumerate(dims):
    V = sp.Matrix([[i**j for j in range(n)] for i in range(n)]).inv()
    old, coeff = coeff, {}
    for p in box:
        values = [old[p[:d]+(i,)+p[d+1:]] for i in range(n)]
        coeff[p] = tuple(sum(V[p[d],i]*values[i][k] for i in range(n)) for k in range(3))

u,v,w = xyz = sp.symbols("u v w")  # a-3, b-3, c-3
G = [sp.Poly.from_dict({p:cs[k] for p,cs in coeff.items()}, xyz, domain=sp.QQ)
     for k in range(3)]
outside = (12,8,11)
assert tuple(P.eval(dict(zip(xyz,(i-3 for i in outside)))) for P in G) == gamma(*outside,check=True)
D = G[1]**2 - 4*G[0]*G[2]

def stats(name,P):
    vals = P.coeffs()
    print(name, "degrees",P.degree_list(), "nonzero",len(vals),
          "negative",sum(1 for t in vals if t<0), "min nonzero",min(vals),
          "constant",P.TC(), "common denominator",P.clear_denoms()[0])

for i,P in enumerate(G):
    stats("gamma"+str(i),P)
stats("D",D)
print("D positive linear coefficients:", [D.coeff_monomial(t) for t in xyz])
separators = {}
for k in range(1,65):
    P = k*G[1]-k*k*G[0]-G[2]  # -k^2 G(-1/k)
    if P.TC() > 0 and min(P.coeffs()) > 0:
        separators[k] = P
print("Coefficientwise strict separators -1/k, k =",list(separators))
if separators:
    k = 6 if 6 in separators else next(iter(separators))
    stats("separator k="+str(k), separators[k])
if D.TC() > 0 and min(D.coeffs()) > 0:
    print("D strictly positive on the whole shifted orthant; no negative intervals.")
elif not separators:
    counts = Counter()
    for b,c in product(range(3,21),repeat=2):
        Q = sp.Poly(D.as_expr().subs({v:b-3,w:c-3}),u)
        if Q.TC() > 0 and min(Q.coeffs()) > 0:
            counts["positive by coefficients"] += 1
        else:
            iso = Q.intervals(inf=0,eps=sp.Rational(1,8))
            counts["nonnegative root count "+str(len(iso))] += 1
            if iso:
                print("b,c",b,c,"isolators in a-3",iso)
    print("Slice results",dict(counts))
```
