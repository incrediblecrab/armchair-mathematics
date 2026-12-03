```python
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from time import monotonic

import numpy as np
from scipy.optimize import linprog

start = monotonic()
pairs = [(0, 1), (0, 2), (1, 2)]
pm = [3, 5, 6]
up = [k for k in range(1, 255)
      if all(not (k >> s & 1) or all(k >> t & 1 for t in range(8) if t & s == s)
             for s in range(8))]
def blocker(k):
    return sum(1 << t for t in range(8)
               if all(s & t for s in range(8) if k >> s & 1))
bi = [up.index(blocker(k)) for k in up]
assert len(up) == 18 and all(bi[bi[i]] == i for i in range(len(up)))

# In a vertex-minimal counterexample we can color any completion of one side
# that is smaller than the join. Try fixed mixtures of such colorings. For
# each completion certify the worst possible value of EVERY Hall cut.
# Type D is a bitset of pairs of independent terminals at distance exactly 2:
# a shared neighbor forces the pair's palette overlap to be at least one.
# Types 8,9,10 instead mean an arbitrary already-colorable side with its
# specified pair adjacent, using turn 6's sharp recoloring (no size premise).
def gadgets():
    yield "none", 0, [], -1
    for j,(u,v) in enumerate(pairs):
        for length in (1,2,3):
            path = [u,*range(3,3+length-1),v]
            yield f"path{j}:{length}",length-1,list(zip(path,path[1:])),j if length==1 else -1
    for legs in product((1,2,3), repeat=3):
        e, top = [], 4
        for i,k in enumerate(legs):
            path = [i,*range(top,top+k-1),3]
            top += k-1
            e.extend(zip(path,path[1:]))
        yield "tree"+"".join(map(str,legs)),top-3,e,-1
    for n in (4,5,6,7):
        reps = set()
        for T in __import__("itertools").permutations(range(n),3):
            key = min(tuple((sgn*t+b)%n for t in T) for sgn in (-1,1) for b in range(n))
            if key in reps:
                continue
            reps.add(key)
            edges = [(3+i,3+(i+1)%n) for i in range(n)]+[(j,3+t) for j,t in enumerate(T)]
            yield f"C{n}:{T}",n,edges,-1

gad = list(gadgets())
def columns(n,e):
    adj = [0]*(3+n)
    for u,v in e:
        adj[u] |= 1<<v
        adj[v] |= 1<<u
    out = []
    for I in range(1<<(3+n)):
        if any(I>>u&1 and I&adj[u] for u in range(3+n)):
            continue
        if all(I>>u&1 or I&adj[u] for u in range(3,3+n)):
            out.append(I)
    return out

@lru_cache(None)
def rat(x):
    return F(float(x)).limit_denominator(10**7)

def supports(D,n,cols):
    if D >= 8:
        j = D-8
        ed = pm[j]
        cols = [I for I in cols if I&ed != ed]
    E = np.array([[1]*len(cols)]+[[I>>i&1 for I in cols] for i in range(3)],dtype=int)
    rhsE = [8,3,3,3]
    B = [[-(I>>i&1) for I in cols] for i in range(3,3+n)]
    rhsB = [-3]*n
    if D < 8:
        for j,s in enumerate(pm):
            if D>>j&1:
                B.append([-int(I&s==s) for I in cols])
                rhsB.append(-1)
    else:
        for s in pm:
            if s != ed:
                B.append([2*int(I&s==s) for I in cols])
                rhsB.append(3)
    B = np.asarray(B,dtype=int).reshape((-1,len(cols)))
    A = np.vstack((E,B))
    rhs = rhsE + rhsB
    z = []
    for U in up:
        c = [-((U>>(I&7))&1) for I in cols]
        sol = linprog(c,A_eq=E,b_eq=rhsE,A_ub=B if len(B) else None,
                      b_ub=rhsB if len(B) else None,method="highs-ds")
        assert sol.success,(D,n,sol.message)
        # Exact dual upper bound, plus exact attainment. Only active terms
        # are needed for either integer-matrix multiplication.
        y = [rat(v) for v in np.r_[sol.eqlin.marginals,sol.ineqlin.marginals]]
        assert all(v<=0 for v in y[4:])
        nz = [i for i,v in enumerate(y) if v]
        from math import lcm
        den = lcm(*(y[i].denominator for i in nz))
        yy = np.asarray([int(den*y[i]) for i in nz],dtype=np.int64)
        assert np.all(yy@A[nz,:] <= den*np.asarray(c))
        bound = -sum(v*r for v,r in zip(y,rhs))
        js = np.flatnonzero(sol.x>0)
        x = [rat(sol.x[j]) for j in js]
        xd = lcm(*(v.denominator for v in x))
        xx = np.asarray([int(v*xd) for v in x],dtype=np.int64)
        assert all(v>=0 for v in x) and list(E[:,js]@xx)==[xd*r for r in rhsE]
        assert np.all(B[:,js]@xx<=xd*np.asarray(rhsB,dtype=int))
        assert -sum(v*c[j] for j,v in zip(js,x)) == bound
        z.append(bound)
    return tuple(z)

families = [[] for _ in range(11)]
for name,n,e,direct in gad:
    cols = columns(n,e)
    for D in range(8):
        if direct>=0 and D>>direct&1:
            continue  # Adding this edge would create a triangle.
        families[D].append((n,name,supports(D,n,cols)))
for D in (8,9,10):
    families[D].append((0,"adjacent-recoloring",supports(D,0,list(range(8)))))
print("exact support bounds computed, gadgets",len(gad),"upward Hall cuts",len(up),
      "elapsed",round(monotonic()-start,1),flush=True)

def nondominated(fam,limit):
    pool = {}
    for n,name,s in sorted(fam):
        if n<=limit and s not in pool:
            pool[s]=(n,name,s)
    return [v for s,v in pool.items()
            if not any(t!=s and all(a<=b for a,b in zip(t,s)) for t in pool)]

def mixture(L,R):
    caps = [g[2] for g in L]+[tuple(g[2][j] for j in bi) for g in R]
    C = np.array(caps,dtype=float).T
    a,b = len(L),len(R)
    sol = linprog([0]*(a+b)+[1],
                  A_ub=np.c_[C,-np.ones(len(up))],b_ub=np.zeros(len(up)),
                  A_eq=[[1]*a+[0]*(b+1),[0]*a+[1]*b+[0]],b_eq=[1,1],
                  method="highs-ds")
    assert sol.success
    ws = list(map(rat,sol.x[:-1]))
    assert min(ws)>=0 and sum(ws[:a])==sum(ws[a:])==1
    bound = max(sum(w*g[i] for w,g in zip(ws,caps) if w) for i in range(len(up)))
    dual = list(map(rat,-sol.ineqlin.marginals))
    assert min(dual)>=0 and sum(dual)==1
    vals = [sum(w*q for w,q in zip(dual,g) if w) for g in caps]
    assert min(vals[:a])+min(vals[a:])==bound
    return bound,([(g[1],str(w)) for w,g in zip(ws,L) if w],
                  [(g[1],str(w)) for w,g in zip(ws[a:],R) if w])

# A new edge uses zero added vertices. Girth, degree, and planarity of all
# completions follow from the distance test and their three-port disk drawings.
# Convex mixing on each whole side preserves all its interior marginals.
jobs = [(i,j) for i in range(11) for j in range(i,11)]
first, last, ex = {}, {}, {}
for limit in (0,1,2,3,4,5,6,7):
    pool = [nondominated(f,limit) for f in families]
    for i,j in jobs:
        if (i,j) in first:
            continue
        v,cert = mixture(pool[i],pool[j])
        last[i,j] = str(v)
        if v<=8:
            first[i,j] = limit
            key = ("both independent" if j<8 else "mixed" if i<8 else "both adjacent",limit)
            ex.setdefault(key,(i,j,str(v),cert))
print("type index 0..7 = close-pair bits (01,02,12); 8..10 = one known adjacent pair")
print("smallest sufficient maximum number of added vertices per side, '-' = no certificate")
for i in range(11):
    print(i,[first.get((min(i,j),max(i,j)),"-") for j in range(11)])
print("uncertified type pairs and exact optimal worst Hall sums for these fixed mixtures",
      [(i,j,last[i,j]) for i,j in jobs if (i,j) not in first])
print("representative rational certificates (types, worst Hall sum in eighths, two mixtures)")
for key,entry in ex.items():
    print(key,entry)
print("A type-pair certificate at k excludes a vertex-minimal counterexample when"
      " both removed sides have more than k vertices. An adjacent-recoloring"
      " column needs no smaller completion. Failed mixtures are not graph witnesses.")
```
