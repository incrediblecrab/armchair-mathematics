```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, lcm
from functools import reduce
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Independently price the control on its actual expanded vertices. This gives
# a from-definitions near-miss certificate against which to compare edits.
E = [(4*i+j,4*i+(j+1)%4) for i in range(3) for j in range(4)]
for i in range(2):
    E += [(4*i+j,4*i+4+j) for j in range(4)]
    E += [(4*i+(j+1)%4,4*i+4+j) for j in range(4)]
E.append((9,11))
L = [1]*4+[11,11,3,3,11,1,11,3,3,2,1,5,9,1,11,7,1,1,11,1,1,1,1,9,1]
def vertex(s,v): return (v+s)%4 if v<4 else v+8*s
G=nx.Graph()
G.add_nodes_from(range(20))
N=20
paths={}
for s in range(2):
    for i,((a,b),ell) in enumerate(zip(E,L)):
        u,v=vertex(s,a),vertex(s,b)
        mid=tuple(range(N,N+ell-1))
        N+=ell-1
        paths[s,i]=mid
        nx.add_path(G,(u,*mid,v))
assert N==len(G) and nx.check_planarity(G)[0] and nx.number_of_selfloops(G)==0
lift=nx.Graph()
for u,v in G.edges:
    for p in (0,1):
        lift.add_edge((u,p),(v,1-p))
og=min(nx.shortest_path_length(lift,(u,0),(u,1)) for u in G)
print("expanded control vertices, edges, planar, odd girth:",N,len(G.edges),True,og,flush=True)

masks=[m for m in range(4096)
       if all(t!=1 or not(m>>a & m>>b & 1) for (a,b),t in zip(E,L))]
seams=[0,1,2,4,8,5,10]
def rotated(m,s):
    t=m&15
    return ((t<<s)|(t>>(4-s)))&15
P,T={},{}
dim=N
for (s,i),mid in paths.items():
    if mid:
        for a,b in product(range(2),repeat=2):
            P[s,i,a,b]=dim
            dim+=1
for s,j in product(range(2),seams):
    T[s,j]=dim
    dim+=1
row,col,data,rhs=[],[],[],[]
def inequality(pos,neg,r=0):
    k=len(rhs)
    for j in pos: row.append(k); col.append(j); data.append(1)
    for j in neg: row.append(k); col.append(j); data.append(-1)
    rhs.append(r)

for (s,i),mid in paths.items():
    if not mid: continue
    for a,b in product(range(2),repeat=2):
        for m in range(1<<len(mid)):
            if (m&(m>>1)) or (a and m&1) or (b and m>>(len(mid)-1)): continue
            inequality([v for j,v in enumerate(mid) if m>>j&1],[P[s,i,a,b]])
for s in (0,1):
    for m in masks:
        terms=[vertex(s,i) for i in range(4,12) if m>>i&1]
        terms += [P[s,i,m>>a&1,m>>b&1] for i,(a,b) in enumerate(E) if paths[s,i]]
        inequality(terms,[T[s,rotated(m,s)]])
for j in seams:
    inequality([i for i in range(4) if j>>i&1]+[T[0,j],T[1,j]],[],31)
H=coo_matrix((data,(row,col)),shape=(len(rhs),dim)).tocsr()
res=linprog(np.r_[-np.ones(N),np.zeros(dim-N)],A_ub=H,b_ub=rhs,method='highs-ds')
assert res.success,res.message
f=[Fraction(float(x)).limit_denominator(10**6) for x in res.x[:N]]
D=lcm(*(x.denominator for x in f))
w=[int(x*D) for x in f]
g=reduce(gcd,w)
w=[v//g for v in w]
assert min(w)>=0

# Separate integer MWIS, not relying on the values of any auxiliary LP variables.
def price_path(mid,a,b):
    absent,present=0,None
    for j,v in enumerate(mid):
        allow=not ((not j and a) or (j==len(mid)-1 and b))
        absent,present=max(absent,present if present is not None else -1),absent+w[v] if allow else None
    return max(absent,present if present is not None else -1)
price={(s,i,a,b):price_path(mid,a,b) for (s,i),mid in paths.items() if mid
       for a,b in product(range(2),repeat=2)}
values={}
for s in (0,1):
    for m in masks:
        v=sum(w[vertex(s,i)] for i in range(4,12) if m>>i&1)
        v+=sum(price[s,i,m>>a&1,m>>b&1] for i,(a,b) in enumerate(E) if paths[s,i])
        key=(s,rotated(m,s))
        values[key]=max(values.get(key,-1),v)
byseam=[sum(w[i] for i in range(4) if j>>i&1)+values[0,j]+values[1,j] for j in seams]
W,A=sum(w),max(byseam)
print("primitive weights by vertex ID (run length encoded as weight:count):",flush=True)
from itertools import groupby
print(" ".join(f"{a}:{len(list(z))}" for a,z in groupby(w)))
print("weight frequencies:",sorted(Counter(w).items()))
print("maximum weights conditional on global seam masks",seams,":",byseam)
print("W, A, W/A, 11A-5W:",W,A,Fraction(W,A),11*A-5*W,flush=True)
assert Fraction(W,A)==Fraction(68,31)
```
