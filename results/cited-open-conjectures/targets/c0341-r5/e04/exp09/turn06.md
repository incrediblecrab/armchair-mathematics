```python
import itertools as it
from collections import Counter
from fractions import Fraction
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix

def edge(u,v): return min(u,v),max(u,v)
B = nx.icosahedral_graph()
be = sorted(edge(u,v) for u,v in B.edges())
mid = {e:12+i for i,e in enumerate(be)}
M = nx.Graph()
for (a,b),m in mid.items(): M.add_edges_from(((a,m),(b,m)))
for a,b,c in it.combinations(range(12),3):
    if all(e in mid for e in ((a,b),(a,c),(b,c))):
        x,y,z = mid[a,b],mid[a,c],mid[b,c]
        M.add_edges_from(((x,y),(y,z),(z,x)))
t = (1,5,4,10,7,0,11,2,6,3,9,8)
r = t+tuple(mid[edge(t[a],t[b])] for a,b in be)
def rot(e): return edge(r[e[0]],r[e[1]])
me = sorted(edge(u,v) for u,v in M.edges())
oo = sorted({tuple(sorted((e,rot(e),rot(rot(e))))) for e in me})
mask = 0x4626e9d695
H = nx.Graph()
H.add_nodes_from(range(42))
H.add_edges_from(e for i,o in enumerate(oo) if mask>>i&1 for e in o)
miss = [e for e in me if not H.has_edge(*e)]
w = [2,2,2,2,2,2,1,2,1,2,2,1,1,1,1,1,2,1,1,1,2,2,2,0,2,2,2,2,2,1,0,2,2,2,1,2,2,2,0,2,2,2]
assert nx.check_planarity(M)[0]
J = list(nx.find_cliques(nx.complement(H)))
a = max(sum(w[v] for v in I) for I in J)
assert sum(w)==66 and a==29

# Compute an exact optimum coloring without identifying rotated columns or
# imposing equalities on their masses. Keep all saturated independent sets:
# saturation allows only weight-zero vertices to be dropped from a maximal set.
sets = set()
for I in J:
    if sum(w[v] for v in I)!=29: continue
    base = sum(1<<v for v in I if w[v])
    zero = [v for v in I if not w[v]]
    for n in range(len(zero)+1):
        for keep in it.combinations(zero,n): sets.add(base+sum(1<<v for v in keep))
sets = sorted(sets)
C = np.array([[int(s>>v&1) for s in sets] for v in range(42)]+[[1]*len(sets)],dtype=np.int32)
rhs = [29]*42+[66]
# Request a basic point and reconstruct the coefficients on its support
# over Q; no floating-point tolerance is used to accept a certificate.
lp = linprog(np.zeros(len(sets)),A_eq=C,b_eq=rhs,method="highs-ds")
assert lp.success,lp.message
supp = np.flatnonzero(lp.x>1e-8)
D = Matrix(C[:,supp].tolist())
sol,params = D.gauss_jordan_solve(Matrix(rhs))
assert not params.rows and D*sol==Matrix(rhs) and all(x>0 for x in sol)
q = [Fraction(int(x.p),int(x.q)) for x in sol]
scale = lcm(*(x.denominator for x in q))
cert = [(sets[j],int(x*scale)) for j,x in zip(supp,q)]
assert sum(x for s,x in cert)==66*scale
assert all(sum(x for s,x in cert if s>>v&1)==29*scale for v in H)
assert all(not any(s>>u&1 and s>>v&1 for u,v in H.edges()) for s,_ in cert)
print("independent new seed: optimum 66/29; saturated columns, witness columns, common scale",
      len(sets),len(cert),scale)
print("optimum coloring certificate (independent-set bitmask, multiplicity):",
      [(hex(s),x) for s,x in cert])

# For each missing pair compute both parity distances in the actual seed.
# A same-parity seed walk of length L gives an explicit retraction of a
# restored path, preserving *every* coloring and therefore the exact optimum.
K = nx.Graph()
K.add_nodes_from(range(84))
for u,v in H.edges():
    for p in (0,1): K.add_edge(2*u+p,2*v+1-p)
dist = dict(nx.all_pairs_shortest_path_length(K))
assert min(dist[2*v].get(2*v+1,1000) for v in H)==9
types = Counter()
ex = {}
for u,v in miss:
    de,do = [dist[2*u].get(2*v+p,1000) for p in (0,1)]
    lengths = tuple(L for L in range(2,6) if L+(de if L%2 else do)>=9)
    for L in lengths:
        p = nx.shortest_path(K,2*u,2*v+(L%2))
        walk = [z//2 for z in p]
        assert len(walk)-1<=L and (L-len(walk)+1)%2==0
        while len(walk)-1<L: walk[0:0]=[u,walk[1]]
        assert walk[0]==u and walk[-1]==v and all(H.has_edge(a,b) for a,b in zip(walk,walk[1:]))
    types[de,do,lengths]+=1
    ex.setdefault(lengths,(u,v))
print("missing pairs by (even distance, odd distance, admissible lengths)",sorted(types.items()))
print("endpoint examples by admissible lengths",sorted(ex.items()))
poly=[1]
for (_,_,ls),n in types.items():
    for _ in range(n):
        poly=[a+b for a,b in it.zip_longest(poly,[0]+[len(ls)*x for x in poly],fillvalue=0)]
print("exact qualifying repairs for 1,2,3 paths",poly[1:4],
      "all numbers of paths, including zero",sum(poly))
assert sum(poly)==3**60

# The separate integral threshold coloring gives the requested mass-7
# law with marginals 3, without rotation averaging. Verify every overlap.
col=[7,56,70,88,14,73,67,28,88,11,49,22,56,22,88,7,104,67,67,52,7,7,56,56,41,112,7,112,37,22,73,74,97,52,104,35,112,97,7,84,14,14]
assert all(x.bit_count()==3 for x in col) and all(not(col[u]&col[v]) for u,v in H.edges())
slack=Counter()
for u,v in miss:
    for L in range(2,6):
        if L+dist[2*u].get(2*v+1-(L%2),1000)<9: continue
        h=(col[u]&col[v]).bit_count()
        slack[L,L//2-(h if L%2 else 3-h)]+=1
assert all(z>=0 for L,z in slack)
print("integral mass-7 law: (length, overlap-inequality slack): count",sorted(slack.items()))
```
