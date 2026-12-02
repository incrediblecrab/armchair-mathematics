```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache, reduce
from collections import defaultdict, Counter
from math import gcd
import numpy as np
import sympy as sp
import networkx as nx
from scipy.optimize import linprog

hex2 = [(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]
neg = [(0,15),(0,63),(3,15),(3,63),(12,15),(12,63),(15,0),(15,3),
       (3,0),(3,3),(7,15),(12,7),(14,3),(14,15),(15,7),
       (7,63),(8,0),(14,0),(14,63),(16,0),(47,63),(14,7),(63,63)]
def orbit(m,first=False):
    maps = [(1,0),(-1,2)] if first else product((1,-1),range(6))
    return {sum(((m>>i)&1)<<((a*i+b)%6) for i in range(6)) for a,b in maps}
def key(m,n):
    return tuple(sorted((min(orbit(m)),min(orbit(n)))))
def contains0(m):
    return (any(((m>>i)&(m>>(i+3))&1) for i in range(3)) or
            m&21==21 or m&42==42)

# In each layer the triangle vertices are unimodular pyramid apices:
# e5 alone, or e6 and v with determinant 1 on coordinates 5,6.
# Hence only the colored hexagon subconfiguration needs testing.
@lru_cache(None)
def layer(m,n):
    X = [(*p,0,0) for i,p in enumerate(hex2) if m>>i&1]
    X += [(0,0,*p) for i,p in enumerate(hex2) if n>>i&1]
    if contains0(m) or contains0(n):
        X += [(0,0,0,0)]
    N = len(X)
    if not N:
        return ("quadratic",0,1)
    W = np.array([(1,*p) for p in X],dtype=np.int64).T
    rows = tuple(sp.Matrix(W.T).rref()[1])
    r = len(rows)
    A = W[list(rows)]
    @lru_cache(None)
    def det(R,C):
        if not R:
            return 1
        return sum((-1)**j*int(W[R[-1],i])*det(R[:-1],C[:j]+C[j+1:])
                   for j,i in enumerate(C)) * (-1)**(len(R)-1)
    vol = {}
    supports = {}
    totalvol = 0
    for B in combinations(range(N),r):
        d = abs(det(rows,B))
        if not d:
            continue
        vol[B] = reduce(gcd,(abs(det(R,B)) for R in combinations(range(5),r)))
        mat = A[:,list(B)]
        adj = np.rint(np.linalg.inv(mat)*d).astype(np.int64)
        assert np.array_equal(adj@mat,d*np.eye(r,dtype=np.int64))
        co = adj@A
        inequalities = []
        for i in range(N):
            if i not in B:
                row = np.zeros(N,dtype=np.int64)
                row[i] = d
                row[list(B)] = -co[:,i]
                inequalities.append(row)
        supports[B] = inequalities
        if all(z[np.flatnonzero(z)[0]]<0 for z in inequalities):
            totalvol += vol[B]  # weights -epsilon**i
    assert totalvol >= 1
    # In a unimodular triangulation every degree-two sum has exactly
    # one unordered standard representative, and doubles are mandatory.
    fibers = defaultdict(list)
    for i,j in combinations_with_replacement(range(N),2):
        fibers[tuple(W[:,i]+W[:,j])].append((i,j))
    forced = []
    choices = []
    for F in fibers.values():
        if any(i==j for i,j in F):
            continue
        if len(F)==1:
            forced += F
        else:
            choices.append(F)
    tested = 0
    unresolved = 0
    for picks in product(*choices):
        tested += 1
        G = nx.Graph()
        G.add_nodes_from(range(N))
        G.add_edges_from(forced)
        G.add_edges_from(picks)
        C = [tuple(sorted(c)) for c in nx.find_cliques(G)]
        if len(C)!=totalvol or any(vol.get(c)!=1 for c in C):
            continue
        Z = [z for c in C for z in supports[c]]
        if Z:
            Z = np.array(Z)
            opt = linprog(np.zeros(N),A_ub=-Z,b_ub=-np.ones(len(Z)),
                          bounds=(None,None),method="highs")
            if not opt.success:
                unresolved += 1
                continue
            lift = np.rint(10000*opt.x).astype(np.int64)
            if not np.all(Z@lift>0):
                unresolved += 1
                continue
        return ("quadratic",tested,totalvol)
    return ("unresolved" if unresolved else "nonquadratic",tested,totalvol)

tally = Counter()
for m,n in neg:
    w = len(orbit(m,True))*len(orbit(n))
    low,high = layer(*key(63^m,63^n)),layer(*key(m,n))
    status = tuple(a[0] for a in (low,high))
    tally[status] += w
    print("m,n,weight",m,n,w,"layers (status,graphs tried,volume)",low,high)
print("negative assignments by layer status",sorted(tally.items()))
assert sum(tally.values())==139

# Independently verify the universal-vertex obstruction on a superset
# of the lattice configurations, allowing BOTH heights over every
# nontriangle ray and the origin. Do not duplicate the triangle rays.
# Here check projection first: once a triangle summand is identified,
# it has a single lift, so the partner's complete lift is determined.
for extra in (False,True):
    d = 8 if extra else 6
    X = [(0,)*d]
    for s in ([0,2,6] if extra else [0,2]):
        for p in hex2:
            x = [0]*d
            x[s:s+2] = p
            X.append(tuple(x))
    E = np.eye(d,dtype=np.int64)
    X += [tuple(E[4]),tuple(E[5]),tuple(-2*E[0]-2*E[1]-E[4]-E[5])]
    sums = defaultdict(list)
    for i,j in combinations_with_replacement(range(len(X)),2):
        sums[tuple(a+b for a,b in zip(X[i],X[j]))].append((i,j))
    universal = [i for i in range(len(X)) if all(
        len(sums[tuple(a+b for a,b in zip(X[i],x))])==1 for x in X)]
    assert set(range(len(X)-3,len(X)))<=set(universal)
    D = d+1
    print("lift dimension",D,"triangle vertices universally forced",3,
          "maximum h* degree if flag and unimodular",D+1-3,
          "preserved h* degree",d)
```
