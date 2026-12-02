```python
from itertools import product, permutations
from collections import Counter
from math import comb, prod, factorial, floor, ceil
import numpy as np
import sympy as sp

S = [frozenset(map(int, word)) for word in ("123","145","246","356","16","25","34")]
s = tuple(map(len, S))
slots = range(1, 7)
actions = []
for p in permutations(slots):
    images = [frozenset(p[i-1] for i in A) for A in S]
    if all(A in S for A in images):
        actions.append(tuple(S.index(A) for A in images))
def orbit(mask):
    return {sum(((mask >> i) & 1) << p[i] for i in range(7)) for p in actions}
reps = sorted({min(orbit(mask)) for mask in range(128)})
assert len(actions) == 24 and len(reps) == 22 and sum(len(orbit(m)) for m in reps) == 128

# A capped coordinate equal to s[i] denotes a full type in a flat.
V = list(product(*(range(n+1) for n in s)))
supports = [sum(1 << (i-1) for i in A) for A in S]
outside = np.array([[int(bool(A & ~J)) for A in supports] for J in range(64)], dtype=np.int16)
rank_values = (np.array(V, dtype=np.int16) @ outside.T
               + np.array([J.bit_count() for J in range(64)], dtype=np.int16)).min(axis=1)
rank = dict(zip(V, map(int, rank_values)))
F = sorted((v for v in V if all(
    v[j] == s[j] or rank[v[:j]+(v[j]+1,)+v[j+1:]] > rank[v] for j in range(7)
)), key=rank.__getitem__, reverse=True)
assert F[0] == s and F[-1] == (0,)*7 and rank[s] == 6
idx = {v:i for i,v in enumerate(F)}
r = [rank[v] for v in F]

# For a fixed lower flat, the number of containing upper flats is
# product binom(m[j]-lower[j],upper[j]-lower[j]); full transitions cost 1.
edges = [{} for _ in F]
keys = {}
for i, u in enumerate(F):
    for v in product(*(range(n+1) for n in u)):
        j = idx.get(v)
        if j is None or j == i:
            continue
        gap = r[i]-r[j]
        assert gap > 0 and j > i
        key = tuple((k,v[k],u[k]-v[k]) for k in range(7) if v[k] < u[k] < s[k])
        w = keys.setdefault(key, len(keys))
        edges[i].setdefault(gap, []).append((j,w))

def gamma(mask, t):
    m = [n+t*((mask >> k) & 1) for k,n in enumerate(s)]
    weights = [prod(comb(m[k]-lo, inc) for k,lo,inc in key) for key in keys]
    # B H* = D, D_{v,E}=(-x)^(6-r(v)). Push each solved entry downwards.
    H = [[0]*(6-rv) + [(-1)**(6-rv)] for rv in r]
    for i, h in enumerate(H):
        if i:
            assert h[-1] == 0 and h[:-1] == h[-2::-1]
        for gap, pairs in edges[i].items():
            sign = (-1)**(gap+1)
            term = [sign*sum(h[max(0,k-gap):k+1]) for k in range(len(h)+gap)]
            for j, wi in pairs:
                w, dest = weights[wi], H[j]
                for k, value in enumerate(term):
                    dest[k] += w*value
    h = H[-1]
    a = h[0]
    b = h[1]-5*a
    c = h[2]-10*a-3*b
    assert h == [a,5*a+b,10*a+3*b+c,10*a+3*b+c,5*a+b,a,0]
    return a,b,c

base = gamma(0,0)
def base_mult(v):
    return prod(comb(n,k) for n,k in zip(s,v))
# Independent constant-term check using the spanning-subset expansion of mu.
assert base[0] == sum((-1)**sum(v)*base_mult(v) for v in V if rank[v] == 6)
print("flat patterns by rank:", [r.count(k) for k in range(7)])
print("labelled flats at t=0:", [sum(base_mult(v) for v in F if rank[v]==k) for k in range(7)])
print("base gamma and discriminant:", base, base[1]**2-4*base[0]*base[2], flush=True)

T = sp.Symbol("t")
def interp(values):
    diffs = []
    row = list(values)
    while row:
        diffs.append(row[0])
        row = [y-x for x,y in zip(row,row[1:])]
    p = sum(sp.Rational(d,factorial(k))*prod(T-i for i in range(k)) for k,d in enumerate(diffs))
    return sp.Poly(p,T,domain=sp.QQ), diffs

def coeff_positive(p):
    return p.nth(0)>0 and all(c>=0 for c in p.all_coeffs())

def root_boxes(p):
    if p.degree() <= 0:
        return []
    return p.intervals(inf=0, eps=sp.Rational(1,32))

def integer_samples(boxes):
    ans = {0,1}
    for (lo,hi), mult in boxes:
        ans.update(range(max(0,floor(lo)-1),ceil(hi)+2))
    return sorted(ans)

data = []
disc_boxes = []
integer_hits = []
gamma_sign_exceptions = []
for mask in reps:
    vals = [base] + [gamma(mask,t) for t in range(1,7)]
    ps = [interp(seq[:6])[0] for seq in zip(*vals)]
    # Degree <=5: newly chosen copies of types still partial in the upper
    # flat are coloops there; these rank increments total <=5 before E.
    assert [p.eval(6) for p in ps] == list(vals[6])
    a,b,c = ps
    disc = b*b-4*a*c
    data.append((mask,a,b,c,disc))
    boxes = root_boxes(disc)
    if boxes or disc.is_zero:
        disc_boxes.append((mask,boxes,disc.is_zero))
    for n in integer_samples(boxes):
        if disc.eval(n)<0:
            integer_hits.append((mask,n,tuple(p.eval(n) for p in ps),disc.eval(n)))
    for k,p in enumerate(ps):
        if not coeff_positive(p):
            failures = [(n,p.eval(n)) for n in integer_samples(root_boxes(p)) if p.eval(n)<=0]
            if failures:
                gamma_sign_exceptions.append((mask,k,failures))
    if mask == 127:
        print("all-types ray, Newton coefficients for a,b,c:",
              [interp(seq[:6])[1] for seq in zip(*vals)])

print("mask representatives:", reps)
print("discriminant degree histogram:", sorted(Counter(d.degree() for _,a,b,c,d in data).items()))
print("nonnegative-real discriminant root boxes (omitted masks have none):", disc_boxes)
print("negative-discriminant integer witnesses:", integer_hits)
print("nonpositive gamma coefficient integer exceptions:", gamma_sign_exceptions)
for name,j,maxdeg in [("a",1,5),("b",2,5),("c",3,5),("discriminant",4,10)]:
    pols = [row[j] for row in data]
    print(name, "positive-constant/nonnegative-power-coefficient certificates:",
          sum(bool(coeff_positive(p)) for p in pols), "/", len(pols),
          "; smallest strictly positive coefficient:",
          min(q for p in pols for q in p.all_coeffs() if q>0))
for z in [sp.Rational(-1),sp.Rational(-1,2),sp.Rational(-1,3),sp.Rational(-1,4),sp.Rational(-1,8)]:
    certs = [-(a+b*z+c*z*z) for mask,a,b,c,d in data]
    if all(coeff_positive(p) for p in certs):
        print("common strict gamma-root separator:", z, "; lower bound on -Gamma(z):", min(p.nth(0) for p in certs))
```
