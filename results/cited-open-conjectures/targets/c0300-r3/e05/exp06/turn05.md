```python
from itertools import combinations, permutations, product
from collections import Counter
from fractions import Fraction as F
from functools import reduce
from math import lcm, gcd
import networkx as nx
import numpy as np
from scipy.optimize import linprog

def rat(x):
    return F(float(x)).limit_denominator(10**7)

def trace(m,ports):
    return sum(((m>>v)&1)<<i for i,v in enumerate(ports))

def local(g,ports):
    # Maximal extensions that preserve the trace suffice for nonnegative weights.
    ans={}
    for s in range(8):
        if any(ports[i]==ports[j] and ((s>>i)^(s>>j))&1 for i,j in combinations(range(3),2)):
            continue
        take={v for i,v in enumerate(ports) if s>>i&1}
        if any(g.has_edge(u,v) for u,v in combinations(take,2)):
            continue
        rem=set(g)-set(ports)-set().union(*(set(g[v]) for v in take))
        ext=list(nx.find_cliques(nx.complement(g.subgraph(rem)))) if rem else [[]]
        ans[s]=[sum(1<<v for v in take.union(t)) for t in ext]
    return ans

sharp=nx.Graph([(0,4),(4,1),(0,5),(5,1),(0,2),(2,3),(3,1),(5,6)])
B=range(4)
NB=[tuple(j for j in B if j!=i) for i in B]
rows=[(4,6,6),(4,6,6),(6,6,4),(6,6,4)]
tabs=[local(sharp,row) for row in rows]
T=[t for t in product(*(h.keys() for h in tabs))
   if all(not ((t[i]>>NB[i].index(j))&(t[j]>>NB[j].index(i))&1)
          for i,j in combinations(B,2))]
cols=[(i,s,m) for i in B for s in tabs[i] for m in tabs[i][s]]
n=len(T)+len(cols)+1
eq=[np.r_[np.ones(len(T)),np.zeros(len(cols)+1)]]
for i in B:
    for s in tabs[i]:
        eq.append(np.array([int(t[i]==s) for t in T]+[-int(j==i and z==s) for j,z,m in cols]+[0]))
ub=[[0]*len(T)+[-int(j==i and (m>>v)&1) for j,s,m in cols]+[1] for i in B for v in range(7)]
lp=linprog([0]*(n-1)+[-1],A_eq=eq,b_eq=[1]+[0]*(len(eq)-1),
           A_ub=ub,b_ub=[0]*28,method='highs-ds')
assert lp.success
z=list(map(rat,lp.x))
p=z[-1]
mass={t:x for t,x in zip(T,z) if x}
y=[(j,s,m,x) for (j,s,m),x in zip(cols,z[len(T):]) if x]
assert min(z)>=0 and sum(mass.values())==1
for i in B:
    for s in tabs[i]:
        assert sum(x for j,a,m,x in y if j==i and a==s)==sum(x for t,x in mass.items() if t[i]==s)
    for v in range(7):
        assert sum(x for j,s,m,x in y if j==i and m>>v&1)>=p
w0=list(map(rat,-lp.ineqlin.marginals))
assert min(w0)>=0 and sum(w0)==1
# The automorphisms preserving the matching of singleton ports act transitively on blocks.
w=[sum(w0[7*i+v] for i in B)/4 for v in range(7)]
w[0]=w[1]=(w[0]+w[1])/2
w[2]=w[3]=(w[2]+w[3])/2
D=lcm(*(x.denominator for x in w))
u=[int(x*D) for x in w]
d=reduce(gcd,u)
u=[x//d for x in u]
M=[{s:max(sum(u[v] for v in range(7) if m>>v&1) for m in ms) for s,ms in h.items()} for h in tabs]
alpha=max(sum(M[i][s] for i,s in enumerate(t)) for t in T)
assert F(alpha,4*sum(u))==p
print("exceptional all-sharp graph: p*, chi_f, local integer weights, trace tables, alpha, total weight:",
      p,1/p,u,M,alpha,4*sum(u),flush=True)
print("lower certificate support sizes global/local, common denominator:",
      len(mass),len(y),lcm(*(x.denominator for x in z)),flush=True)

codes=["GPq?jG","OqMB?KO?G@?A?B?@?AO?B","OhcGGc@GG?_@?@O?_@K@@",
       "OhcGIC@?GC_@?@?C__K@@","OhdGGC@?G?_@?H?C_GKC@",
       "OlCHGD@?G?_H@@?A`?K?`","Ohc?G?D_o?GPHA??ACGQA"]
pieces=[]
for k,code in enumerate(codes):
    if k in (1,4):  # Every one of these punctures already has exact optimum 3/8.
        continue
    g=nx.from_graph6_bytes(code.encode())
    aut=list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    for r in sorted(g):
        if g.degree(r)==3 and r==min(f[r] for f in aut):
            h=g.copy()
            h.remove_node(r)
            pieces.append(((k,r),h,tuple(sorted(g[r]))))
q=nx.Graph()
for i in range(7):
    q.add_edges_from([(i,(i+1)%7),(i,7+i),(7+i,7+(i+2)%7)])
q.remove_node(9)
q.remove_edge(0,1)
pieces.extend([("Q",q,(1,2,11)),("S",sharp,(4,6,6))])

profiles=[]
for ab,ac,bc,abc in product(range(6),repeat=4):
    a,b,c=5-ab-ac-abc,5-ab-bc-abc,5-ac-bc-abc
    t=(13-a-b-c-ab-ac-bc-abc,a,b,ab,c,ac,bc,abc)
    if min(t)>=0:
        profiles.append(t)
P=list(permutations(range(3)))
def move(s,p):
    z=[0]*8
    for i,x in enumerate(s):
        z[sum(((i>>j)&1)<<k for k,j in enumerate(p))]=x
    return tuple(z)
def canon(s):
    return min(move(s,p) for p in P)

families={}
for name,g,ports in pieces:
    h=local(g,ports)
    ms=[(s,m) for s in h for m in h[s]]
    V=sorted(g)
    H=np.array([[int(s==a) for s,m in ms] for a in h])
    A=np.array([[(m>>v)&1 for s,m in ms] for v in V])
    good=set()
    for t in profiles:
        if any(t[a] for a in range(8) if a not in h):
            continue
        rhs=[t[a] for a in h]
        lp=linprog(np.zeros(len(ms)),A_eq=H,b_eq=rhs,A_ub=-A,b_ub=[-5]*len(V),method='highs-ds')
        if lp.status==2:
            continue
        assert lp.success
        ix=np.flatnonzero(lp.x>1e-10)
        zs=[(ms[i][0],ms[i][1],rat(lp.x[i])) for i in ix]
        assert all(x>0 for s,m,x in zs)
        assert all(sum(x for s,m,x in zs if s==a)==t[a] for a in h)
        assert all(sum(x for s,m,x in zs if m>>v&1)>=5 for v in V)
        good.add(t)
    families[name]=good
    print("verified 5/13 local laws",name,len(good),flush=True)
print("sharp laws:",sorted(families["S"]))
ordinary=[k for k in families if k!="S"]
orbits=sorted({canon(s) for k in ordinary for s in families[k]})
masks={s:sum(1<<i for i,k in enumerate(ordinary) if any(move(s,p) in families[k] for p in P))
       for s in orbits}
# Pick a small collection of templates covering all ordinary blocks, minimizing
# the total number of distinct orderings needed in the tetrahedral test.
dp={0:(0,())}
for s in orbits:
    cost=len({move(s,p) for p in P})
    for used,(v,seq) in list(dp.items()):
        new=used|masks[s]
        item=(v+cost,seq+(s,))
        if new not in dp or item<dp[new]:
            dp[new]=item
cost,chosen=dp[(1<<len(ordinary))-1]
print("5/13 covering templates, total orbit size:",chosen,cost)
for k in ordinary:
    print("root, compatible ordered template:",
          k,min(s for seed in chosen for p in P if (s:=move(seed,p)) in families[k]))
print("templates shared with Q, descending number of ordinary types covered:",
      sorted(((masks[s].bit_count(),s) for s in {canon(t) for t in families["Q"]}),reverse=True))
```
