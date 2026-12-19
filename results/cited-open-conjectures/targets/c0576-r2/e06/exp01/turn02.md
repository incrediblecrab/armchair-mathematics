```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

E = 255
def mask(xs): return sum(1 << (x-1) for x in xs)
def pts(s): return tuple(i for i in range(1,9) if s >> (i-1) & 1)
lines = {mask((i,j,i^j)) for i,j in combinations(range(1,8),2)}
def primal(s): return min(s.bit_count(),2) if s.bit_count() <= 2 or s in lines else 3
rk = [s.bit_count()-3+primal(E^s) for s in range(256)]
cl = [s | mask(i for i in pts(E^s) if rk[s | mask((i,))] == rk[s]) for s in range(256)]
F = [s for s in range(256) if cl[s]==s]
R = [s for s in F if rk[s]==3]
H = [s for s in F if rk[s]==4]
def sub(x,y): return x&y==x
group = []
for a,b,c in permutations(range(1,8),3):
    if a^b == c: continue
    perm = [0,a,b,a^b,c,a^c,b^c,a^b^c,8]
    group.append({s:mask(perm[i] for i in pts(s)) for s in R})
triples = {t for t in combinations(R,3) if all(cl[i|j]==E for i,j in combinations(t,2))}
orbits = []
while triples:
    t = min(triples)
    o = {tuple(sorted(g[s] for s in t)) for g in group}
    triples -= o
    orbits.append((t,len(o)))

# Primal: nonnegative heights and atom masses. Maximize sum of the three
# chosen heights, each capped at 3. Test attainment of 9, first over Q.
z = {s:i for i,s in enumerate(R+H+[E])}
nvar = len(z)
rows,cols,data,rhs = [],[],[],[]
def row(zterms=(), mterms=(), b=0):
    k = len(rhs)
    for s,v in zterms:
        if s in z:
            rows.append(k); cols.append(z[s]); data.append(v)
    for i,v in mterms:
        rows.append(k); cols.append(i); data.append(v)
    rhs.append(b)
caps = {}
for s in z:
    caps[s] = len(rhs)
    row([(s,1)],b=2 if s in R else 6)
intervals = 0
for A,B in permutations(F,2):
    if not sub(A,B): continue
    intervals += 1
    diff = rk[B]-rk[A]
    Gs = [g for g in F if g not in (A,B) and sub(A,g) and sub(g,B)]
    if diff == 1:
        row([(A,1),(B,-1)])
    elif diff == 2:
        row([(g,1) for g in Gs]+[(A,1-len(Gs)),(B,-1)])
    else:
        atoms = [g for g in Gs if rk[g]==rk[A]+1]
        masses = [(atom,i) for i,atom in enumerate(atoms,nvar)]
        nvar += len(atoms)
        row([(A,1),(B,-1)],[(i,1) for _,i in masses])
        for g in Gs:
            row([(g,1),(A,-1)],[(i,-1) for atom,i in masses if sub(atom,g)])
M = coo_matrix((data,(rows,cols)),shape=(len(rhs),nvar),dtype=np.int64).tocsr()
M.sum_duplicates()
def exact_vec(v):
    f = [Fraction(float(x)).limit_denominator(100000) for x in v]
    den = lcm(*(x.denominator for x in f))
    assert den < 10**12
    return np.array([int(x*den) for x in f],dtype=np.int64),den
print("strict intervals, matrix",intervals,M.shape,flush=True)
stats = defaultdict(lambda:[0,0])
survivors = []
for k,(t,n) in enumerate(orbits):
    obj = np.zeros(nvar,dtype=np.int64)
    b = np.array(rhs,dtype=np.int64)
    for s in t:
        obj[z[s]] = 1
        b[caps[s]] = 3
    res = linprog(-obj,A_ub=M,b_ub=b,bounds=(0,None),method="highs-ds")
    assert res.success,res.message
    dual,d = exact_vec(-res.ineqlin.marginals)
    assert min(dual)>=0 and min(M.T@dual-d*obj)>=0, ("dual",k)
    ub = Fraction(int(b@dual),d)
    x,p = exact_vec(res.x)
    assert min(x)>=0 and max(M@x-p*b)<=0 and Fraction(int(obj@x),p)==ub, ("primal",k)
    stats[ub][0] += 1
    stats[ub][1] += n
    if ub==9:
        survivors.append(k)
        print("feasible over Q",k,[pts(s) for s in t],"height denominators",
              Counter(Fraction(int(x[i]),p).denominator for i in z.values()),flush=True)
print("exact maxima of sum (orbit count, labeled count)",dict(sorted(stats.items())))
print("rationally feasible orbit IDs",survivors)
```
