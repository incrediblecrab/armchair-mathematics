```python
from fractions import Fraction
from itertools import chain
import networkx as nx
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack

upper = [[12,14,15],[12,17,19],[13,22,23],[18,24],[21,27,29],[19,31],
         [16,24,27],[25,30,35],[23,28,37],[26,39,40],[34,37],[32,36,41],
         [13],[17],[16,24],[16,27],[],[22],[20],[20,22],[25],[23,28],
         [],[],[33],[26],[35],[],[29],[37],[32,36],[38],[38],[34,39],
         [],[],[],[38],[],[41],[41],[]]
G=nx.Graph()
G.add_nodes_from(range(42))
G.add_edges_from((v,u) for v,ns in enumerate(upper) for u in ns)
w=[2,1,2,2,2,2,1,2,1,2,2,2,2,1,1,1,1,1,2,2,2,1,1,2,2,2,2,2,1,1,2,2,2,2,2,0,0,2,2,2,0,2]
assert G.number_of_edges()==60
I=sorted(tuple(sorted(s)) for s in nx.find_cliques(nx.complement(G))
         if sum(w[v] for v in s)==29)
Z=[i for i in G if w[i]==0]
n=len(I)+len(Z)
D=np.zeros((43,n),int)
for j,s in enumerate(I):
    D[list(s),j]=1
    D[42,j]=1
for j,v in enumerate(Z,len(I)): D[v,j]=-1
b=np.array([29]*42+[66])
# D*y=b is a rational coloring supported on tight sets, with explicit
# excess coverage variables. Its positive columns impose equalities on
# EVERY optimal weighting. Seek simultaneous positivity by free scaling.
S=csr_matrix(D)
T=hstack([S,S,csr_matrix(-b[:,None])],format="csr")
p=linprog(np.r_[np.zeros(n),-np.ones(n),0],A_eq=T,b_eq=b,
          bounds=[(0,None)]*n+[(0,1)]*n+[(0,None)],method="highs-ds")
assert p.success,p.message
z=np.rint(p.x[n:2*n]).astype(int)
assert np.max(np.abs(p.x[n:2*n]-z))<1e-6
B=np.column_stack([D,-b])
ix=np.flatnonzero(np.r_[p.x[:n],p.x[-1]]>1e-8)
rhs=sp.Matrix(b-D@z)
x,par=sp.Matrix(B[:,ix]).gauss_jordan_solve(rhs)
if par.rows:x=x.subs({a:0 for a in par})
assert min(x)>=0
a=list(map(sp.Integer,z))+[sp.Integer(0)]
for j,t in zip(ix,x):a[j]+=t
assert sp.Matrix(B)*sp.Matrix(a)==sp.Matrix(b)
a=[v/(1+a[-1]) for v in a[:-1]]
assert sp.Matrix(D)*sp.Matrix(a)==sp.Matrix(b)
rows=[[1]*42];rhs=[66]
for j in range(len(I)):
    if a[j]>0:
        rows.append(D[:42,j].tolist());rhs.append(29)
for j,v in enumerate(Z,len(I)):
    if a[j]>0:
        rows.append([int(i==v) for i in G]);rhs.append(0)
R=sp.Matrix(rows)
piv=R.T.rref()[1]
Q=R[list(piv),:]
q=sp.Matrix([rhs[j] for j in piv])
print("exact primal: positive independent sets, overcovered vertices, common denominator:",
      sum(t>0 for t in map(Fraction,a[:len(I)])),
      [(v,str(a[j])) for j,v in enumerate(Z,len(I)) if a[j]>0],
      sp.ilcm(*[t.q for t in a]))
print("rank of certified universal equalities:",len(piv),"of 42")
sol,params=Q.gauss_jordan_solve(q)
if not params.rows:
    assert list(sol)==w
    print("The 66:29 weighting is unique among real nonnegative weights of total 66.")
else:
    print("affine hull outer bound (v:weight):",[(i,str(t)) for i,t in enumerate(sol)])
    print("parameters:",list(params))
print("one exact rank certificate, independent equation rows as vertex masks (all tight unless singleton):",
      [hex(sum(int(Q[j,i])<<i for i in range(42))) for j in range(Q.rows)])
```
