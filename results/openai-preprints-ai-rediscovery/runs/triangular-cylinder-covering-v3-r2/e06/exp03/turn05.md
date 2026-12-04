```python
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil
from random import Random
from time import monotonic

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Unit-grid costs. Condition on the xy choices; each z layer is an s-t cut.
def cut(T, A):
    A = set(A)
    layers = {}
    for i, j, k in T:
        if (i, j) not in A:
            layers.setdefault(k, {}).setdefault(i, set()).add(j)
    B, C = set(), set()
    for k, adj in layers.items():
        right = {}
        def augment(i, seen):
            for j in sorted(adj[i]):
                if j not in seen:
                    seen.add(j)
                    if j not in right or augment(right[j], seen):
                        right[j] = i
                        return True
            return False
        for i in sorted(adj):
            augment(i, set())
        # Residual reachable vertices give a cut of the same size as the matching.
        X = set(adj) - set(right.values())
        Y = set()
        todo = list(X)
        while todo:
            i = todo.pop()
            for j in adj[i] - Y:
                Y.add(j)
                assert j in right
                if right[j] not in X:
                    X.add(right[j])
                    todo.append(right[j])
        assert len(set(adj)-X) + len(Y) == len(right)
        B.update((i,k) for i in set(adj)-X)
        C.update((j,k) for j in Y)
    assert all((i,j) in A or (i,k) in B or (j,k) in C for i,j,k in T)
    return len(A)+len(B)+len(C)

# A floating LP proposes both witnesses. The bounds used below depend only
# on integer checks of every site demand and every available pair capacity.
def relax(T, forbidden=frozenset()):
    if not T:
        return F(0), F(0), {}
    cols, rows = {}, []
    for i,j,k in T:
        ls = [(1,i,k),(2,j,k)]
        if (i,j) not in forbidden:
            ls.append((0,i,j))
        rows.append([cols.setdefault(p,len(cols)) for p in ls])
    rr = [a for a,r in enumerate(rows) for _ in r]
    cc = [b for r in rows for b in r]
    mat = coo_matrix(([-1.]*len(cc),(rr,cc)),shape=(len(T),len(cols))).tocsr()
    sol = linprog(np.ones(len(cols)), A_ub=mat, b_ub=-np.ones(len(T)), method="highs")
    assert sol.success
    Q = 25200
    dual = [max(0,round(-float(v)*Q)) for v in sol.ineqlin.marginals]
    primal = [max(0,round(float(v)*Q)) for v in sol.x]
    load = [0]*len(cols)
    for d,r in zip(dual,rows):
        for b in r:
            load[b] += d
        primal[r[0]] += max(0,Q-sum(primal[b] for b in r))
    assert all(sum(primal[b] for b in r)>=Q for r in rows)
    lo, hi = F(sum(dual),max(1,max(load))), F(sum(primal),Q)
    assert lo <= hi
    return lo, hi, {(i,j):sol.x[b] for (t,i,j),b in cols.items() if t==0}

def solve(T, seconds=8):
    T = tuple(sorted(T))
    allxy = {(i,j) for i,j,k in T}
    best = min(cut(T,set()), cut(T,allxy))
    lo, hi, xs = relax(T)
    nodes, deadline = 0, monotonic()+seconds
    def branch(R, yes, no, lp):
        nonlocal best,nodes
        nodes += 1
        L,_,v = lp
        if len(yes)+ceil(L)>=best:
            return
        for t in (0.25,0.5,0.75,0.99999):
            best = min(best,cut(T,yes|{p for p,x in v.items() if x>=t}))
        if len(yes)+ceil(L)>=best:
            return
        if monotonic()>deadline:
            raise TimeoutError
        assert v
        p = min(v,key=lambda p:(abs(v[p]-0.5),p))
        T1 = tuple(s for s in R if s[:2]!=p)
        branch(T1,yes|{p},no,relax(T1,no))
        if len(yes)+ceil(L)<best:
            branch(R,yes,no|{p},relax(R,no|{p}))
    try:
        branch(T,set(),set(),(lo,hi,xs))
        low = best
    except TimeoutError:
        low = ceil(lo)
    return low,best,lo,hi,nodes

# K = conv(000,(1,1,a),(1,a,1),(a,1,1)), a=1/32.
# Facets: x+y+z <= 2+a; (1+a)x <= y+z and its permutations.
# Testing the worst corner of each closed cube is exact.
def inner(n):
    return [(i,j,k) for i,j,k in product(range(n),repeat=3)
            if 32*(i+j+k+3)<=65*n and
            33*(i+1)<=32*(j+k) and 33*(j+1)<=32*(i+k) and
            33*(k+1)<=32*(i+j)]

for n in (5,10,14,20):
    T = inner(n)
    q = n-4
    if q & (q-1) == 0:
        S = {(2+i,2+j,2+(i^j)) for i,j in product(range(q),repeat=2)}
        assert S.issubset(T)
        assert all(len({(p[a],p[b]) for p in S})==q*q for a,b in combinations(range(3),2))
        A = {(i,j) for i,j,k in T}
        assert cut(T,A)==q*q
        print("tetra",n,"boxes",len(T),"exact cut",q*q,
              "base lower bound",F(q*q,n*n),"(pair-disjoint sites)")
    else:
        L,U,l,u,nodes = solve(T)
        print("tetra",n,"boxes",len(T),"integer", (L,U), "fractional",(str(l),str(u)),
              "nodes",nodes,"base lower bound",F(L,n*n))
print("tetra coordinate half-shadow",F(31,64))

# Search separately for a convex inner grid on which integrality actually
# improves the fractional bound. K = conv(S)+[0,1]^3; its inner unit grid
# consists precisely of the translates with anchors in conv(S) ∩ Z^3
# (subtract the cube support function from every supporting inequality).
def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))
def cross(x,y):
    return (x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0])
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def sites(S):
    facets = []
    for p,r,s in combinations(S,3):
        v = cross(sub(r,p),sub(s,p))
        b = dot(v,p)
        w = [dot(v,t)-b for t in S]
        if max(w)==min(w)==0:
            continue
        if max(w)<=0:
            facets.append((v,b))
        elif min(w)>=0:
            facets.append((tuple(-x for x in v),-b))
    if not facets:
        return []
    return [p for p in product(*(range(min(t),max(t)+1) for t in zip(*S)))
            if all(dot(v,p)<=b for v,b in facets)]
def area2(pts):
    pts = sorted(set(pts))
    def half(ps):
        h = []
        for p in ps:
            while len(h)>=2:
                u,v = h[-2:]
                if (v[0]-u[0])*(p[1]-u[1])>(v[1]-u[1])*(p[0]-u[0]):
                    break
                h.pop()
            h.append(p)
        return h
    h = half(pts)[:-1]+half(pts[::-1])[:-1]
    return abs(sum(x*v-y*u for (x,y),(u,v) in zip(h,h[1:]+h[:1])))
def shadow(S,a,b):
    ps = [(p[a],p[b]) for p in S]
    return F(area2(ps),2)+1+sum(max(t)-min(t) for t in zip(*ps))

rng = Random(20261204)
witness = None
t0 = monotonic()
for trial in range(2500):
    if monotonic()-t0>60:
        break
    d = rng.choice([4,5,6,7])
    S = rng.sample(list(product(range(d),repeat=3)),rng.choice([4,5,6,7]))
    T = sites(S)
    if not T:
        continue
    l,u,_ = relax(T)
    if u>=ceil(l):
        continue
    halfshadow = min(shadow(S,a,b) for a,b in combinations(range(3),2))/2
    L,U,_,_,nodes = solve(T,1)
    score = (u<halfshadow<=L,L==U,-abs(halfshadow-L))
    if witness is None or score>witness[0]:
        witness = (score,trial,S,len(T),str(l),str(u),L,U,str(halfshadow),nodes)
    if score[:2]==(True,True):
        break
print("integrality search (score,trial,vertices,sites,LP bounds,integer bounds,half-shadow,nodes):",
      witness)
```
