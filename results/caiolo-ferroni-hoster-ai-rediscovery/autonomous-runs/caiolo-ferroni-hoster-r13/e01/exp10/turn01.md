```python
from math import comb
from fractions import Fraction
from functools import lru_cache
import numpy as np
import sympy as sp

@lru_cache(None)
def branch(cap, lines, s):
    types = [(r, r-2*j, j) for r in range(cap) for j in range(r//2+1)]
    types.append((cap, 0, lines))
    below = []
    for r, i, j in types:
        row = {}
        for k, (t, u, v) in enumerate(types):
            if t > r or v > j:
                continue
            c = comb(j,v)*sum(comb(j-v,w)*comb(i,u-w)*s**w
                              for w in range(max(0,u-i), min(j-v,u)+1))
            if c:
                row[k] = c
        below.append(row)
    return [t[0] for t in types], below

def gamma(a,b,m,n):
    ar, an = branch(4,a,m)
    br, bn = branch(5,b,n)
    flats = sorted((r+s,i,j) for i,r in enumerate(ar)
                   for j,s in enumerate(br) if r+s < 7)
    flats.append((7,len(ar)-1,len(br)-1))
    flags = {}
    for r,i,j in flats:
        f = [1] + [0]*((1 << max(0,r-1))-1)
        for u,cu in an[i].items():
            for v,cv in bn[j].items():
                k = ar[u]+br[v]
                if not 0 < k < r:
                    continue
                start = 1 << (k-1)
                c = cu*cv
                for h,z in enumerate(flags[u,v]):
                    f[start+h] += c*z
        flags[i,j] = f
    beta = f.copy()
    for bit in (1,2,4,8,16,32):
        for h in range(64):
            if h & bit:
                beta[h] -= beta[h^bit]
    g = [0]*4
    for s in range(32):
        if not s & (s << 1):
            g[s.bit_count()] += beta[63^s]
    return tuple(g)

def disc(A,B,C,D):
    return B**2*C**2 - 4*A*C**3 - 4*B**3*D - 27*A**2*D**2 + 18*A*B*C*D

def chow(g):
    return [sum(c*comb(6-2*j,i-j) for j,c in enumerate(g) if j <= i <= 6-j)
            for i in range(7)]

asymmetric = [(4,11,3,17),(12,4,19,3),(4,5,3,4)]
for p in asymmetric:
    g = gamma(*p)
    print("tuple, H* ascending, gamma ascending, discriminant:", p, chow(g), g, disc(*g))

# A projected flag uses at most cap-1 lines before the branch top.
# Each used line has at most one singleton choice throughout that flag.
# Thus the separate degree bounds in (a,b,m,n) are (3,4,3,4).
origin = (4,4,3,3)
degrees = (3,4,3,4)
shape = tuple(d+1 for d in degrees)
def differences(values):
    out = values.copy()
    for axis in range(4):
        t = np.moveaxis(out,axis,0)
        for k in range(1,len(t)):
            t[k:] = t[k:] - t[k-1:-1]
    return out

values = np.empty(shape+(4,),dtype=object)
for h in np.ndindex(shape):
    values[h] = gamma(*(p+k for p,k in zip(origin,h)))
newton = differences(values)

def evaluate(p):
    t = newton
    for x,x0,d in zip(p,origin,degrees):
        v = np.array([comb(x-x0,j) for j in range(d+1)],dtype=object)
        t = np.tensordot(v,t,axes=(0,0))
    return tuple(t)
for p in asymmetric+[(51,83,104,97)]:
    assert evaluate(p) == gamma(*p)

# Try to certify common root separators throughout the entire integer orthant.
rows = list(map(tuple,newton.reshape(-1,4)))
active = [g for g in rows if any(g)]
rat = sorted({Fraction(p,q) for p in range(1,11) for q in range(1,91)},
             key=lambda z:(z.numerator+z.denominator,z.denominator))
def at_minus(g,r):
    a,b,c,d = g
    u,v = r.numerator,r.denominator
    return ((a*v-b*u)*v+c*u*u)*v-d*u**3
def uniform_sign(r,sgn):
    return sgn*at_minus(rows[0],r)>0 and all(sgn*at_minus(g,r)>=0 for g in active)
neg = [r for r in rat if uniform_sign(r,-1)]
pos = [r for r in rat if uniform_sign(r,1)]
pair = next(((s,t) for s in neg for t in pos if t>s),None)
print("active Newton cubics:",len(active),"of",len(rows),"; common separators:",pair)
if pair:
    for r in pair:
        e = [at_minus(g,r) for g in rows]
        print("probe -",r,": origin value (denominator cleared), min, max, zero count:",
              e[0],min(e),max(e),e.count(0))
for i in (0,3):
    v = [g[i] for g in rows]
    print("gamma",i,"Newton origin/min/max:",v[0],min(v),max(v))

# Exact discriminant isolation with three asymmetric parameters fixed.
u = sp.symbols("u")
base = (4,11,3,17)
slice_vals = [gamma(base[0],base[1],3+j,base[3]) for j in range(4)]
gp = []
for k in range(4):
    seq = [g[k] for g in slice_vals]
    expr = 0
    for j in range(4):
        expr += seq[0]*sp.prod(u-h for h in range(j))/sp.factorial(j)
        seq = [y-x for x,y in zip(seq,seq[1:])]
    gp.append(sp.Poly(expr,u,domain=sp.QQ))
dp = disc(*gp)
print("slice (4,11,3+u,17): degree, D(0), leading coefficient, roots on [0,infinity):",
      dp.degree(),dp.eval(0),dp.LC(),dp.count_roots(0,sp.oo))

# Independent whole-family discriminant sign test in the multivariate
# binomial basis: individual discriminant degrees are at most 4*degrees.
large = newton
for axis,d in enumerate(degrees):
    T = np.array([[comb(i,j) for j in range(d+1)] for i in range(4*d+1)],dtype=object)
    large = np.moveaxis(np.tensordot(T,large,axes=(1,axis)),0,axis)
D = disc(*np.moveaxis(large,-1,0))
dc = differences(D)
print("discriminant Newton certificate: shape, negative/zero/positive counts, constant, min nonzero:",
      dc.shape,int(np.sum(dc<0)),int(np.sum(dc==0)),int(np.sum(dc>0)),
      dc[(0,)*4],min(abs(x) for x in dc.flat if x))
if np.any(D<0):
    h = tuple(np.argwhere(D<0)[0])
    p = tuple(x+int(k) for x,k in zip(origin,h))
    print("COUNTEREXAMPLE:",p,gamma(*p),disc(*gamma(*p)))
```
