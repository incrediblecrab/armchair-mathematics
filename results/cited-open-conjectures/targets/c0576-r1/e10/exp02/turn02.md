```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from fractions import Fraction
from functools import reduce
from operator import or_
from math import factorial, prod, lcm, isqrt
import numpy as np
from scipy.optimize import linprog

E = tuple(range(10))
Q = (0, 7, 8, 9)
L = list(combinations(E, 2))
T = list(combinations(Q, 3))
special = [tuple(map(int, h)) for h in
           ("0123", "0456", "0157", "0247", "0168", "0348", "0269", "0359")]
common = special + [t for t in combinations(E, 3)
                    if not any(set(t) <= set(h) for h in special + [Q])]
H = common + T
active = list(combinations(Q, 2)) + [(1, 2)]
ix = {l: j for j, l in enumerate(L)}
pars = np.array(list(product(*([(0, 2, 4)]*6 + [(0, 2), (1, 2)]))), dtype=np.int64)
off = np.array(list(product(range(3), repeat=4)), dtype=np.int64)
B = np.zeros((len(pars), len(L)), dtype=np.int64)
B[:, [ix[l] for l in active]] = pars[:, :7]

def star(h, p):
    return B[:, [ix[tuple(sorted((p, q)))] for q in h if q != p]].sum(1)

def C2(x):
    return x*(x-1)//2

def C3(x):
    return x*(x-1)*(x-2)//6

# Every common plane contains at most one of the seven marked lines.
assert all(sum(set(l) <= set(h) for l in active) <= 1 for h in common)
c = np.column_stack([B[:, [ix[l] for l in combinations(h, 2)]].max(1) for h in common]
                    + [np.maximum.reduce([star(t, p) for p in t]) for t in T])
c[:, :8] += pars[:, -1, None]
cq = np.maximum.reduce([star(Q, p) for p in Q]
                       + [B[:, ix[(0, q)]] + B[:, ix[tuple(x for x in Q if x not in (0,q))]]
                          for q in Q[1:]])
o = np.zeros((len(off), len(H)), dtype=np.int64)
o[:, -4:] = off
I = np.array([[set(l) <= set(h) for l in L] for h in H], dtype=np.int64)
w = B*(I.sum(0)-1) - c@I
oi = o@I
shape = (len(pars), len(off))
line = np.zeros(shape, dtype=np.int64)
square = np.zeros_like(line)
for j in range(len(L)):
    np.maximum(line, oi[None, :, j]-w[:, None, j], out=line)
for p in E:
    js = [j for j,h in enumerate(H) if p in h]
    r = c[:,js] - np.column_stack([star(H[j],p) for j in js])
    assert np.all(r >= 0)
    z = o[:,js]
    ss = (r*r).sum(1)[:,None] + 2*r@z.T + (z*z).sum(1)
    roots = np.arange(isqrt(int(ss.max()))+2, dtype=np.int64)**2
    np.maximum(square, star(E,p)[:,None] + np.searchsorted(roots,ss), out=square)

ct = c[:,None,-4:] + off[None,:,:]
v0 = (-(c[:,:-4]**3).sum(1) + ((I.sum(0)-1)*B**3-3*w*B**2).sum(1))[:,None]
v0 = v0 - (ct**3).sum(2) + 3*(B**2)@oi.T
p0 = (-C3(c[:,:-4]).sum(1) + ((1-w)*C2(B)+(I.sum(0)-1)*C3(B)).sum(1))[:,None]
p0 = p0 - C3(ct).sum(2) + C2(B)@oi.T
gap = C3(cq)[:,None] - C3(ct).sum(2)
for l in active[:6]:
    b = B[:,ix[l],None]
    gap += C3(b) - (b+cq[:,None]-ct[:,:,I[-4:,ix[l]].astype(bool)].sum(2))*C2(b)

counts = np.zeros((2,4), dtype=np.int64)
for a in range(1,19):
    V = a**3 + v0 - 3*a*(B**2).sum(1)[:,None]
    P = C3(a-1) + p0 - a*C2(B).sum(1)[:,None]
    for i,mask in enumerate(((V>0)&(P<0), (V>0)&(P<0)&(P==gap))):
        counts[i] += [mask.sum(), (mask&(line<=a)).sum(), (mask&(square<=a)).sum(),
                      (mask&(line<=a)&(square<=a)).sum()]
print("Negative big score counts [raw, line only, square only, both]:")
print("all:", counts[0].tolist(), "comparator P=0:", counts[1].tolist())
print("Minimum defect at a<=18 given [line only, square only, both]:",
      [int(gap[m].min()) for m in ((line<=18),(square<=18),(line<=18)&(square<=18))])

# Independent check of both extremal examples: Hall degrees in the simplicial
# basis for V and the truncated K-product, and primal/dual optimal certificates
# for each upper interval on BOTH matroids.
def bits(f):
    return sum(1<<p for p in f)

def simplicial(a, bs, hs, cs):
    e = bits(E)
    planes = list(map(bits, hs))
    lines = list(map(bits, L))
    coeff = {l:b for l,b in zip(lines, bs)}
    for h,v in zip(planes,cs):
        coeff[h] = v - sum(b for l,b in zip(lines,bs) if l&h==l)
    coeff[e] = a - sum(coeff.values())
    supp = [f for f in coeff if coeff[f]]
    rk = [min(3,u.bit_count()) if any(u&h==u for h in planes) else 4 for u in range(e+1)]
    chi, vol = 1, 0
    for d in (1,2,3):
        for mon in combinations_with_replacement(supp,d):
            if any(rk[reduce(or_, s)] <= len(s) for j in range(1,d+1) for s in combinations(mon,j)):
                continue
            mult = Counter(mon)
            term = prod(prod(coeff[f]-j for j in range(m))//factorial(m) for f,m in mult.items())
            chi += (-1)**d * term
            if d==3:
                vol += (6//prod(factorial(m) for m in mult.values())) * prod(coeff[f] for f in mon)
    return vol,-chi

def optimum(A,b):
    A,b = np.array(A,dtype=np.int64),np.array(b,dtype=np.int64)
    sol = linprog(np.ones(A.shape[1]), A_ub=-A, b_ub=-b, bounds=(0,None), method="highs")
    assert sol.success
    def rat(z):
        f = [Fraction(float(t)).limit_denominator(10000) for t in z]
        d = lcm(*(x.denominator for x in f))
        return np.array([int(x*d) for x in f],dtype=np.int64), d
    x,d = rat(sol.x)
    y,k = rat(-sol.ineqlin.marginals)
    assert min(x)>=0 and min(y)>=0 and np.all(A@x >= d*b) and np.all(A.T@y <= k)
    lower, upper = Fraction(int(y@b),k), Fraction(int(x.sum()),d)
    assert lower == upper
    return lower

def upper_thresholds(bs, hs, cs):
    flats = [(set(f),v) for f,v in zip(L+hs,bs+cs)]
    covers = []
    for u in [set()]+[{p} for p in E]:
        coords = sorted(set(E)-u)
        rows = [(f,v) for f,v in flats if u<f and v>0]
        covers.append(optimum([[q in f for q in coords] for f,v in rows], [v for f,v in rows]))
    line_max = max(b+sum(v-b for h,v in zip(hs,cs) if set(l)<=set(h)) for l,b in zip(L,bs))
    return str(covers[0]), str(max(covers[1:])), line_max

for label,a,par,ofs in [
    ("max drop",18,(2,4,4,4,4,2,0,1),(0,2,2,2)),
    ("max drop to zero",11,(0,0,0,0,4,4,0,1),(0,0,0,2))
]:
    i, = np.flatnonzero(np.all(pars==par,axis=1))
    j, = np.flatnonzero(np.all(off==ofs,axis=1))
    bs = B[i].tolist()
    for tag,hs,cs in [("relaxed",H,(c[i]+o[j]).tolist()),
                      ("comparator",common+[Q],c[i,:-4].tolist()+[int(cq[i])])]:
        print(label,tag,"independent (V,P):",simplicial(a,bs,hs,cs),
              "exact top budgets [empty,max point,max line]:",upper_thresholds(bs,hs,cs))
```
