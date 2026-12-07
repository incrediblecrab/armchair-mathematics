```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import itertools as it, math
from fractions import Fraction as F
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
assert len(E) == 30 and nx.check_planarity(G)[0]

def graph(p):
    H = nx.Graph()
    H.add_nodes_from(range(12))
    paths = []
    for i, ((u,v),l) in enumerate(zip(E,p)):
        for L in (2*l,9-2*l):
            k = len(H)
            path = [u,*range(k,k+L-1),v]
            nx.add_path(H,path)
            paths.append((i,L,path))
    assert len(H)==222 and nx.check_planarity(H)[0]
    return H,paths

def odd_girth(H):
    cover = nx.Graph()
    for u,v in H.edges():
        cover.add_edge((u,0),(v,1))
        cover.add_edge((u,1),(v,0))
    return min(nx.shortest_path_length(cover,(v,0),(v,1)) for v in H)

def term_masks(p):
    return [m for m in range(4096)
            if all(l!=4 or not ((m>>u)&(m>>v)&1) for (u,v),l in zip(E,p))]

def rationals(x,cap):
    r = [F(float(v)).limit_denominator(cap) if abs(v)>1e-10 else F(0) for v in x]
    d = math.lcm(*(v.denominator for v in r))
    return [v.numerator*(d//v.denominator) for v in r],d

def independent_max(w,paths,masks):
    tables = []
    for _,L,path in paths:
        u,v = path[0],path[-1]
        t = {}
        for a,b in it.product(range(2),repeat=2):
            # Interior optimum, conditioned on the two terminal membership bits.
            skip,take = 0,None
            for j,h in enumerate(path[1:-1],1):
                newtake = None if (j==1 and a) or (j==L-1 and b) else skip+w[h]
                skip,take = max(skip,take if take is not None else skip),newtake
            t[a,b] = max(skip,take if take is not None else skip)
        tables.append((u,v,t))
    return max(sum(w[v] for v in range(12) if (m>>v)&1)+
               sum(t[(m>>u)&1,(m>>v)&1] for u,v,t in tables) for m in masks)

def unrestricted_weights(H,paths,masks,expected):
    # One independent weight variable for EVERY vertex, including all 210 interiors.
    # For each conditional branch optimum introduce an epigraph variable. Every
    # interior independent set gives a lower bound on that variable; together the
    # mask inequalities are exactly "every independent set has weight <= 1".
    K = len(H)
    rows,cols,vals,rhs = [],[],[],[]
    def add(terms,b):
        r = len(rhs)
        for j,x in terms:
            rows.append(r); cols.append(j); vals.append(x)
        rhs.append(b)
    aux = []
    for _,L,path in paths:
        if L==1: continue
        u,v = path[0],path[-1]
        z = {}
        h = L-1
        for a,b in it.product(range(2),repeat=2):
            z[a,b] = K
            for x in range(1<<h):
                if x&(x>>1) or (a and x&1) or (b and (x>>(h-1))&1): continue
                add([(path[j+1],1) for j in range(h) if (x>>j)&1]+[(K,-1)],0)
            K += 1
        aux.append((u,v,z))
    for m in masks:
        add([(v,1) for v in range(12) if (m>>v)&1]+
            [(z[(m>>u)&1,(m>>v)&1],1) for u,v,z in aux],1)
    A = coo_matrix((vals,(rows,cols)),shape=(len(rhs),K)).tocsr()
    lp = linprog(np.r_[-np.ones(len(H)),np.zeros(K-len(H))],A_ub=A,b_ub=rhs,
                 bounds=(0,None),method="highs-ds")
    assert lp.success,lp.message
    for cap in (128,2048,32768,1048576,33554432):
        w,d = rationals(lp.x[:len(H)],cap)
        if min(w)<0: continue
        g = math.gcd(*w)
        if not g: continue
        w = [x//g for x in w]
        alpha = independent_max(w,paths,masks)
        if F(sum(w),alpha)==expected: return w,alpha
    raise ArithmeticError(("weight reconstruction failed",lp.fun))

def coloring(p,masks,ratio):
    a,b = ratio.numerator,ratio.denominator
    slack = a-2*b
    B = np.array([[(m>>v)&1 for m in masks] for v in range(12)],dtype=np.int8)
    R = np.array([B[u]*B[v] for u,v in E],dtype=np.int8)
    eq = np.vstack((np.ones(len(masks),dtype=np.int8),B))
    h = [a]+[b]*12
    lo = [max(0,b-l*slack) for l in p]
    hi = [min(b,(4-l)*slack) for l in p]
    A = np.vstack((-R,R))
    c = np.zeros(len(masks))
    lp = linprog(c,A_ub=A,b_ub=[-v for v in lo]+hi,A_eq=eq,b_eq=h,method="highs-ds")
    assert lp.success,lp.message
    ii = np.flatnonzero(lp.x>1e-10)
    for cap in (512,8192,131072,2097152):
        y,d = rationals(lp.x[ii],cap)
        if min(y)<0 or sum(y)!=a*d: continue
        if any(sum(int(B[v,j])*t for j,t in zip(ii,y))!=b*d for v in range(12)): continue
        r = [sum(int(row[j])*t for j,t in zip(ii,y)) for row in R]
        if all(x*d<=z<=v*d for x,z,v in zip(lo,r,hi)):
            return d,[(masks[j],t) for j,t in zip(ii,y)]
    raise ArithmeticError("color reconstruction failed")

for string,ratio in (("144331332343422133342322331133",F(23,10)),
                     ("141432424443131333333323333333",F(16,7))):
    p = tuple(map(int,string))
    H,paths = graph(p)
    s = sum(1<<i for i,l in enumerate(p) if l==4)
    masks = term_masks(p)
    g = odd_girth(H)
    assert g==9
    # Independent full-graph check of every one-edge obstruction.
    single = {}
    for i,l in enumerate(p):
        if l==3:
            gp,_ = graph(p[:i]+(4,)+p[i+1:])
            single[i] = odd_girth(gp)
    assert max(single.values())<=7
    w,alpha = unrestricted_weights(H,paths,masks,ratio)
    d,colors = coloring(p,masks,ratio)
    print("profile",string,"unit mask",s,"independent terminal masks",len(masks),
          "odd girth",g,"promoted odd girths",single)
    print("exact chi",ratio,"W",sum(w),"A",alpha,"3W-7A",3*sum(w)-7*alpha)
    print("positive terminals",[(v,w[v]) for v in range(12) if w[v]])
    print("positive branch weights (edge index,length,interior vector in increasing-terminal order)",
          [(i,L,[w[v] for v in path[1:-1]]) for i,L,path in paths if any(w[v] for v in path[1:-1])])
    print("matching coloring (scale, (mask,multiplicity) list)",d,colors,flush=True)
print("orbit 9802 independent terminal masks",
      len(term_masks(tuple(4 if (9802>>i)&1 else 2 for i in range(30)))))
```
