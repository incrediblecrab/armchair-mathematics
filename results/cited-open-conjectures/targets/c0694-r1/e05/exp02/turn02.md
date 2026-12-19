```python
from itertools import permutations, combinations, combinations_with_replacement
from collections import Counter
from math import factorial, prod
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint, linprog

P = list(permutations(range(4)))
def mul(p,q): return tuple(q[a] for a in p)
def typ(p):
    seen=set(); lengths=[]
    for a in range(4):
        if a not in seen:
            k=0
            while a not in seen:
                seen.add(a); k+=1; a=p[a]
            lengths.append(k)
    return {(1,1,1,1):0,(1,1,2):1,(2,2):2,(1,3):3,(4,):4}[tuple(sorted(lengths))]
cl=[[p for p in P if typ(p)==k] for k in range(5)]
T,F=cl[1],cl[4]
cube=Counter(mul(mul(a,b),c) for a in T for b in T for c in T)
print("T^3 coefficients:",[cube[c[0]] for c in cl],flush=True)
assert all((cube[p]-int(p in T)-int(p in T+F))%3==0 for p in P)
print("T^2 coefficients:",[sum(mul(t,c[0]) in T for t in T) for c in cl],flush=True)

# Check whether the two one-block incidence structures can be identified,
# which would permit pairing two occupied directions on full Latin slices.
import networkx as nx
def graph(S):
    g=nx.Graph()
    for p in P:
        g.add_node(p, odd=typ(p) in (1,4))
    for p in P:
        if not g.nodes[p]["odd"]:
            for t in S: g.add_edge(p,mul(t,p))
    return g
gm=nx.isomorphism.GraphMatcher(graph(T),graph(F),node_match=lambda a,b:a==b)
iso=gm.is_isomorphic()
print("T/F parity-preserving incidence isomorphism:",iso,flush=True)
if iso: print("isomorphism permutation on lex S4:",[P.index(gm.mapping[p]) for p in P],flush=True)

sh=list(combinations_with_replacement(range(5),4))
ev=[s for s in sh if sum(i in (1,4) for i in s)%2==0]
od=[s for s in sh if s not in ev]
def size(s):
    return 24*prod(len(cl[i]) for i in s)//prod(factorial(k) for k in Counter(s).values())
def incidence(S):
    a=np.zeros((len(od),len(ev)),dtype=int)
    for j,s in enumerate(ev):
        for i,k in enumerate(s):
            for t in S:
                v=tuple(sorted(s[:i]+(typ(mul(t,cl[k][0])),)+s[i+1:]))
                a[od.index(v),j]+=1
    return a
M=np.vstack((incidence(T),incidence(F)))
b=np.array(list(map(size,od))*2)
lo=np.zeros(len(ev),dtype=int); hi=np.array(list(map(size,ev)))
lo[0]=hi[0]=1
for j,s in enumerate(ev):
    if s.count(0)==3 or s in ((0,0,1,1),(0,0,4,4)): hi[j]=0
print("unrestricted necessary pinned orbit equations", M.shape,flush=True)
r=linprog(np.zeros(len(ev)),A_eq=M,b_eq=b,bounds=list(zip(lo,hi)),method="highs")
print("LP",r.message,flush=True)
r=milp(np.zeros(len(ev)),integrality=np.ones(len(ev)),bounds=Bounds(lo,hi),
       constraints=LinearConstraint(M,b,b),options={"time_limit":12})
print("MILP",r.message,flush=True)
if r.x is not None:
    z=np.rint(r.x).astype(int)
    assert np.array_equal(M@z,b) and np.all(lo<=z) and np.all(z<=hi)
    print("verified marginal total and counts:",sum(z),z.tolist(),flush=True)
```
