```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import itertools as it, math, random, time
from collections import Counter, defaultdict
from fractions import Fraction as F
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
U = (1<<30)-1
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
aut = [[1<<ix[tuple(sorted((a[u],a[v])))] for u,v in E]
       for a in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
inc = [sum(1<<i for i,e in enumerate(E) if v in e) for v in G]
def six():
    L = [0]
    for d in range(1,7):
        seen, new = set(), []
        for s in L:
            for i in bits(U^s):
                t = s | 1<<i
                if t in seen: continue
                I = list(bits(t))
                orbit = {sum(a[j] for j in I) for a in aut}
                seen.update(orbit)
                if any((m&t).bit_count()>2 for m in inc): continue
                if nx.is_bipartite(nx.Graph([E[j] for j in I])): new.append(min(orbit))
        L = sorted(new)
    return [s for s in L if not nx.is_connected(nx.Graph([E[j] for j in bits(s)]))]

cycles = set()
def visit(P):
    for w in G[P[-1]]:
        if w<=P[0] or w in P or any(G.has_edge(w,u) for u in P[1:-1]): continue
        Q = P+[w]
        if len(Q)>=3 and G.has_edge(w,Q[0]):
            cycles.add(tuple(sorted(ix[tuple(sorted(e))] for e in zip(Q,Q[1:]+Q[:1]))))
        elif len(Q)<7: visit(Q)
for v in G: visit([v])
def comp(n,k):
    if k==1:
        if n>=1: yield (n,)
    else:
        for j in range(1,n-k+2):
            for r in comp(n-j,k-1): yield (j,)+r
def X(i,l): return i*3+l
tabs = []
for I in sorted(cycles,key=lambda q:(len(q),q)):
    tab = defaultdict(set)
    for n in (3,5,7):
        for ls in comp(n,len(I)):
            a = [{1:4,2:1,3:3,4:2,5:2}[t] for t in ls]
            f = sum(1<<i for i,l in zip(I,a) if l==4)
            tab[f].add(tuple(X(i,l) for i,l in zip(I,a) if l!=4))
    tabs.append((sum(1<<i for i in I),{f:sorted(v) for f,v in tab.items()}))

def profiles(s):
    J = list(bits(U^s)); cl = []
    for i in J:
        t = [X(i,l) for l in (1,2,3)]
        cl.append(t); cl.extend([[-u,-v] for u,v in it.combinations(t,2)])
    why = {i:set() for i in J}
    for cm,tab in tabs:
        f = cm&s
        for term in tab.get(f,()): cl.append([-x for x in term])
        for i in bits(cm^f): why[i].update(tab.get(f|1<<i,()))
    with Solver(name='g4',bootstrap_with=cl) as sol:
        def model():
            m = set(sol.get_model())
            return tuple(4 if s>>i&1 else next(l for l in (1,2,3) if X(i,l) in m)
                         for i in range(30))
        sol.set_phases([X(i,2) for i in J])
        base = model() if sol.solve(assumptions=[-X(i,3) for i in J]) else None
        z = 90
        for i in J:
            if () in why[i]: continue
            block = [-X(i,3)]
            for term in sorted(why[i]):
                z += 1
                for x in term: sol.add_clause([-z,x])
                block.append(z)
            sol.add_clause(block)
        if base is None:
            assert sol.solve()
            base = model()
        yield "base",base
        order = J.copy(); random.Random(342921+s).shuffle(order)
        fixed = []
        for l in (3,1):
            for i in order:
                x = X(i,l)
                fixed.append(x if sol.solve(assumptions=fixed+[x]) else -x)
        assert sol.solve(assumptions=fixed)
        yield "polar",model()

def og(p):
    D = np.full((24,24),100,dtype=np.int16); np.fill_diagonal(D,0)
    for (u,v),a in zip(E,p):
        for j in (0,1):
            for k,w in ((j,2*a),(1-j,9-2*a)):
                x,y = 2*u+j,2*v+k
                D[x,y] = D[y,x] = w
    for i in range(24): D = np.minimum(D,D[:,i,None]+D[None,i,:])
    return min(int(D[2*i,2*i+1]) for i in range(12))

M = np.arange(4096)
B = np.asarray([(M>>v)&1 for v in range(12)],dtype=np.int8)
R = np.asarray([B[u]*B[v] for u,v in E],dtype=np.int8)
def recover(a,cap):
    nz = np.flatnonzero(abs(a)>1e-10)
    fs = [F(float(a[i])).limit_denominator(cap) for i in nz]
    d = math.lcm(*(v.denominator for v in fs))
    nums = [v.numerator*(d//v.denominator) for v in fs]
    # Retain arbitrary precision on BOTH sides of the certificate checks.
    small = max(d,sum(map(abs,nums))) < 10**15
    y = np.zeros(len(a),dtype=np.int64 if small else object)
    y[nz] = nums
    return y,d,small

def price(pt):
    p = np.asarray(pt)
    H = p!=4; ok = ~np.any(R[~H],axis=0)
    V = B[:,ok]; D = R[H][:,ok]; n = V.shape[1]; m = len(D)
    eq = np.ones((13,n+1),dtype=np.int8)
    eq[0,-1] = -2; eq[1:,:-1] = V; eq[1:,-1] = -1
    A = np.zeros((2*m+1,n+1),dtype=np.int8)
    A[:m,:-1] = -D; A[:m,-1] = 1; A[m:2*m,:-1] = D; A[-1,-1] = 1
    b = np.r_[p[H],4-p[H],4]; h = np.r_[1,np.zeros(12,dtype=int)]
    c = np.zeros(n+1,dtype=np.int8); c[-1] = -1
    lp = linprog(c,A_ub=A,b_ub=b,A_eq=eq,b_eq=h,method='highs-ds')
    assert lp.success,lp.message
    primal = dual = None
    for cap in (512,8192,131072,2097152,33554432):
        if primal is None:
            y,d,small = recover(lp.x,cap)
            hh,bb = (h,b) if small else (h.astype(object),b.astype(object))
            if min(y)>=0 and np.array_equal(eq@y,hh*d) and np.all(A@y<=bb*d):
                primal = F(int(y[-1]),d)
                if primal==4: return F(9,4)  # Matching lower bound: any paired 9-cycle.
        if dual is None:
            z,f,small = recover(np.r_[lp.eqlin.marginals,lp.ineqlin.marginals],cap)
            e,u = z[:13],z[13:]
            cc = c.astype(np.int64 if small else object)
            if max(u)<=0 and np.all(e@eq+u@A<=cc*f):
                dual = F(-int(e@h+u@b),f)
        if primal is not None and primal==dual: return 2+1/primal
    return None

start = time.monotonic()
L = six()
assert len(L)==2583 and len(aut)==120 and nx.check_planarity(G)[0]
hist = defaultdict(Counter); threes = defaultdict(Counter)
tops = {}; fails = []
for j,s in enumerate(L,1):
    for mode,p in profiles(s):
        assert og(p)==9
        for i,v in enumerate(p):
            if v==3: assert og(p[:i]+(4,)+p[i+1:])<=7
        r = price(p)
        hist[mode][str(r)] += 1; threes[mode][p.count(3)] += 1
        if r is None:
            fails.append((mode,s,''.join(map(str,p))))
        elif mode not in tops or r>tops[mode][0]:
            tops[mode] = (r,s,''.join(map(str,p)))
    if j%600==0 or j==len(L):
        print("six-unit",j,"prices",dict(hist),"max",tops,
              "seconds",round(time.monotonic()-start,1),flush=True)
print("threes",dict(threes),"uncertified",fails[:20],"total uncertified",len(fails))
```
