```python
from itertools import combinations
from functools import cache
from fractions import Fraction
from math import gcd, lcm
from time import monotonic
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Perimeter 0,...,7, shared edge 0-4. Boundary bits in disk order.
edges = [(i,(i+1)%8) for i in range(8)] + [(0,4)]
ports = (1,3,5,7)
ind = [s for s in range(256) if all(not (s>>i & s>>j & 1) for i,j in edges)]
opts = []
for m in range(16):
    blocked = sum(1<<p for j,p in enumerate(ports) if m>>j & 1)
    avail = [s for s in ind if not s & blocked]
    opts.append([s for s in avail if not any(s != t and s&t == s for t in avail)])

# Total exterior mass 8 and each bit has mass 3. Homogeneous vertex (p,d)
# denotes masses p_i/d; all determinant and clipping operations are integral.
cols = [(1,)+tuple(m>>i & 1 for i in range(4)) for m in range(16)] + [(8,3,3,3,3)]
@cache
def det(ids):
    n = len(ids)
    if n == 0: return 1
    return sum((-1)**(n-1+j)*cols[i][n-1]*det(ids[:j]+ids[j+1:])
               for j,i in enumerate(ids) if cols[i][n-1])
def primitive(v):
    g = gcd(*v)
    return tuple(x//g for x in v)
V = set()
for b in combinations(range(16),5):
    d = det(b)
    if not d: continue
    a = [det(b[:i]+(16,)+b[i+1:]) for i in range(5)]
    if not all(x*d>=0 for x in a): continue
    v = [0]*16
    for i,x in zip(b,a): v[i] = x if d>0 else -x
    V.add(primitive(v+[abs(d)]))
V = sorted(V)
H = [tuple(int(i==j) for i in range(17)) for j in range(16)]
print("ambient vertices:",len(V),"conditional maximal-set counts:",list(map(len,opts)),flush=True)

def dot(h,v): return sum(a*b for a,b in zip(h,v))
def clip(V,H,h):
    signs = [dot(h,v) for v in V]
    pos = [i for i,z in enumerate(signs) if z>0]
    neg = [i for i,z in enumerate(signs) if z<0]
    if not neg: return V
    active = [tuple(k for k,a in enumerate(H) if dot(a,v)==0) for v in V]
    stars = [0]*len(H)
    for i,ks in enumerate(active):
        for k in ks: stars[k] |= 1<<i
    bit = [sum(1<<k for k in ks) for ks in active]
    out = {v for v,z in zip(V,signs) if z>=0}
    for i in neg:
        for j in pos:
            common = bit[i]&bit[j]
            if common.bit_count()<10: continue  # dimension 11, an edge needs rank 10
            face = (1<<len(V))-1
            while common:
                f = common & -common
                face &= stars[f.bit_length()-1]
                common -= f
                if face.bit_count()==2: break
            if face.bit_count()!=2: continue
            out.add(primitive([signs[j]*a-signs[i]*b for a,b in zip(V[i],V[j])]))
    H.append(h)
    return sorted(out)

@cache
def oracle(v):
    d = v[-1]
    masks = [m for m,x in enumerate(v[:16]) if x]
    atoms = [(m,s) for m in masks for s in opts[m]]
    incidence = np.array([[s>>i&1 for _,s in atoms] for i in range(8)],dtype=int)
    E = np.array([[int(m==k) for m,_ in atoms]+[0] for k in masks])
    r = linprog([0]*len(atoms)+[-1], A_ub=np.column_stack((-incidence,np.ones(8))),
                b_ub=np.zeros(8), A_eq=E,b_eq=[v[k]/d for k in masks],method="highs")
    assert r.success
    if r.x[-1]>=3-1e-8:
        masses = [Fraction(float(x)).limit_denominator(1000000) for x in r.x[:-1]]
        D = lcm(d,*(x.denominator for x in masses))
        a = [int(x*D) for x in masses]
        assert min(a)>=0 and all(sum(x for x,(m,s) in zip(a,atoms) if m==k)*d == v[k]*D for k in masks)
        assert all(sum(x for x,(_,s) in zip(a,atoms) if s>>i&1)>=3*D for i in range(8))
        return None
    fw = [Fraction(-float(x)).limit_denominator(1000000) for x in r.ineqlin.marginals]
    D = lcm(*(x.denominator for x in fw))
    w = primitive([int(x*D) for x in fw])
    assert min(w)>=0
    weight = [sum(w[i] for i in range(8) if s>>i&1) for s in range(256)]
    h = primitive([max(weight[s] for s in ss) for ss in opts]+[-3*sum(w)])
    assert dot(h,v)<0
    return h,w

start = monotonic()
cuts = []
while True:
    violations = {}
    for v in V:
        ans = oracle(v)
        if ans:
            h,w = ans
            violations[h] = w
    if not violations:
        print("EXACT: all remaining vertices extend; inequalities characterize E_P.")
        break
    rem = set(violations)
    while rem:
        h = max(sorted(rem), key=lambda h:sum(dot(h,v)<0 for v in V))
        rem.remove(h)
        if not any(dot(h,v)<0 for v in V): break
        cuts.append((h,violations[h]))
        V = clip(V,H,h)
        print("cut",len(cuts),"w",violations[h],"vertices",len(V),flush=True)
    if monotonic()-start>200:
        print("partial outer approximation only"); break
print("conditional MWIS inequalities: (coefficients for masks 0..15, constant), w")
for h,w in cuts: print(h,w)
print("remaining vertices",len(V),"denominators",dict(Counter(v[-1] for v in V)))
```
