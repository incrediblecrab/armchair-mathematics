```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import time, itertools, collections, math
from fractions import Fraction
import numpy as np
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from scipy.optimize import linprog

# Exhaustive slices of the 30-independent-length search at k=2.
# Enumerate the unit-edge skeleton up to all core automorphisms, densest first.
# For each skeleton, cover ALL eligible choices of the other lengths in {2,3,4,5}.
start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
allbits = (1 << 30)-1
def bits(x):
    while x:
        a = x & -x
        yield a.bit_length()-1
        x -= a

cycles = {j:set() for j in (3,4,5)}
def walk(s,path,mask):
    v = path[-1]
    for w in G[v]:
        e = 1 << ix[tuple(sorted((v,w)))]
        if w == s and len(path) >= 3:
            cycles[len(path)].add(mask|e)
        elif w > s and w not in path and len(path) < 5:
            walk(s,path+[w],mask|e)
for s in G:
    walk(s,[s],0)
tri,quad,pent = (sorted(cycles[j]) for j in (3,4,5))
auto = [[ix[tuple(sorted((f[u],f[v])))] for u,v in E]
        for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
assert len(auto)==120

# Lex leader: h >=lex pi(h). An auxiliary prefix flag is forced if all
# previous compared coordinates agree; fixed coordinates need no clauses.
clauses = [[-i-1 for i in bits(c)] for c in tri+pent]
top = 30
for perm in auto:
    pairs = [(i+1,j+1) for i,j in enumerate(perm) if i!=j]
    cond = []
    for pos,(x,y) in enumerate(pairs):
        clauses.append(cond+[x,-y])
        if pos+1<len(pairs):
            top += 1
            clauses.extend((cond+[x,top],cond+[-y,top]))
            cond = [-top]

# The five integral subset masses are five colors. Their column memberships
# at a vertex form a 2-subset. SAT only proposes witnesses; check them exactly.
colors = [sum(1<<j for j in c) for c in itertools.combinations(range(5),2)]
def cv(i,c): return 1+10*i+c
def sel(t,e): return 121+30*t+e  # types: disjoint, intersect, unequal
base = [[cv(0,0)]]
for v in G:
    base.append([cv(v,c) for c in range(10)])
    base.extend([-cv(v,c),-cv(v,d)] for c,d in itertools.combinations(range(10),2))
for e,(u,v) in enumerate(E):
    for i,x in enumerate(colors):
        for j,y in enumerate(colors):
            for t,ok in enumerate((not(x&y),bool(x&y),x!=y)):
                if not ok:
                    base.append([-sel(t,e),-cv(u,i),-cv(v,j)])
color_solver = Solver(name="g4",bootstrap_with=base)
stats = collections.Counter()
exception = None
def integral(H,A,B):
    assumptions = [sel(t,e) for t,m in enumerate((H,A,B)) for e in bits(m)]
    stats["SAT_calls"] += 1
    if not color_solver.solve(assumptions=assumptions):
        return None
    model = set(x for x in color_solver.get_model() if x>0)
    X = [next(colors[c] for c in range(10) if cv(i,c) in model) for i in range(12)]
    dis = sum(1<<e for e,(u,v) in enumerate(E) if not(X[u]&X[v]))
    neq = sum(1<<e for e,(u,v) in enumerate(E) if X[u]!=X[v])
    assert H & ~dis == A & dis == B & ~neq == 0
    stats["checked_integral"] += 1
    return X

M = ((np.arange(4096)[None,:] >> np.arange(12)[:,None]) & 1).astype(np.int16)
O = np.stack([M[u]*M[v] for u,v in E])
def rat(xs):
    fs = [Fraction(float(x)).limit_denominator(10**7) for x in xs]
    d = math.lcm(*(f.denominator for f in fs))
    return np.array([f.numerator*(d//f.denominator) for f in fs],dtype=object),d

def exact_leaf(H,A,B):
    global exception
    L = np.array([1 if (H>>e)&1 else 2 if (A>>e)&1 else 3 if (B>>e)&1
                  else 5 for e in range(30)],dtype=int)
    assert all(sum(L[e] for e in bits(c)) not in (3,5) for c in tri+quad+pent)
    allowed = np.flatnonzero(~np.any(O[L==1],axis=0))
    n = len(allowed)
    p = L%2
    eq = np.vstack((np.ones(n,dtype=int),M[:,allowed]))
    eq = np.column_stack((eq,[-2]+[-1]*12))
    ub = np.column_stack(((2*p[:,None]-1)*O[:,allowed],1-p))
    rhs = L//2
    beq = np.array([1]+[0]*12)
    cost = np.array([0]*n+[-1])
    r = linprog(cost,A_ub=ub,b_ub=rhs,A_eq=eq,b_eq=beq,
                bounds=(0,None),method="highs-ds")
    assert r.success,r.message
    idx = np.flatnonzero(r.x>1e-10)
    x,d = rat(r.x[idx])
    y,h = rat(np.r_[r.eqlin.marginals,r.ineqlin.marginals])
    z,w = y[:13],y[13:]
    assert idx[-1]==n and min(x)>=0 and max(w)<=0
    assert np.all(eq[:,idx]@x == beq.astype(object)*d)
    assert np.all(ub[:,idx]@x <= rhs.astype(object)*d)
    assert np.all(z@eq+w@ub <= cost.astype(object)*h)
    b = Fraction(int(x[-1]),d)
    assert Fraction(int(z[0]+w@rhs),h) == -b
    stats["exact_fractional_leaves"] += 1
    if exception is None or b<exception[0]:
        exception = (b,L.tolist(),d,[(int(allowed[i]),int(j)) for i,j in zip(idx[:-1],x[:-1])],
                     h,[int(j) for j in y])
        print("integral obstruction; best exact b, profile, primal and dual",exception,flush=True)
    if b<2:
        D = nx.Graph()
        for e,(u,v) in enumerate(E):
            for q in (0,1):
                D.add_edge((u,q),(v,q^int(p[e])),weight=int(L[e]))
        og = min(nx.shortest_path_length(D,(v,0),(v,1),weight="weight") for v in G)
        print("COUNTEREXAMPLE k=2, odd girth",og,"chi",2+1/b,flush=True)
        raise SystemExit

def cover(H):
    # Forbidden sums are exactly 111, 113, 122, 1112, 11111.
    A = B = allbits^H
    conflicts = []
    for c in tri:
        m = c & ~H
        if m.bit_count()==1: B &= ~m
        if m.bit_count()==2: conflicts.append(m)
    for c in quad:
        m = c & ~H
        if m.bit_count()==1: A &= ~m
    conflicts = [m for m in conflicts if m&A==m]
    cache = set()
    def rec(A,B):
        if (A,B) in cache: return
        cache.add((A,B))
        if integral(H,A,B) is not None: return
        core = set(color_solver.get_core())
        # A robust witness must work even when a path can be either 2 or 3.
        # If it fails, split on a pair that cannot both have length 2, or
        # on one ambiguous edge. Lengths 4 and 5 are covered in either branch.
        candidates = [m for m in conflicts if A&m==m]
        if candidates:
            m = max(candidates,key=lambda m:sum(sel(1,e) in core for e in bits(m)))
            a,b = list(bits(m))
            rec(A^(1<<a),B)
            rec(A^(1<<b),B)
        elif A&B:
            e = max(bits(A&B),key=lambda j:(sel(1,j) in core)+(sel(2,j) in core))
            rec(A^(1<<e),B)
            rec(A,B^(1<<e))
        else:
            exact_leaf(H,A,B)
    rec(A,B)

print("k=2, edges",E,"small cycle counts",list(map(len,(tri,quad,pent))),flush=True)
blocks = []
for m in range(20,-1,-1):
    card = CardEnc.atleast(list(range(1,31)),bound=m,top_id=top,encoding=EncType.seqcounter)
    with Solver(name="g4",bootstrap_with=clauses+blocks+card.clauses) as S:
        count = raw = 0
        while time.monotonic()-start < 235 and S.solve():
            model = set(x for x in S.get_model() if 1<=x<=30)
            H = sum(1<<(j-1) for j in model)
            assert H.bit_count()==m
            cover(H)
            count += 1
            orb = {sum(1<<f[i] for i in bits(H)) for f in auto}
            raw += len(orb)
            block = [-j for j in sorted(model)]
            blocks.append(block)
            S.add_clause(block)
        done = time.monotonic()-start < 235
        print("unit edges",m,"complete" if done else "partial",
              "skeleton orbits",count,"labeled skeletons",raw,
              "cumulative",dict(stats),"seconds",round(time.monotonic()-start,1),flush=True)
        if not done: break
color_solver.delete()
```
