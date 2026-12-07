```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
import networkx as nx

def instance(n,k):
    E=list(combinations(range(n),2))
    ix={e:i for i,e in enumerate(E,1)}
    F=[[-ix[e] for e in combinations(T,2)] for T in combinations(range(n),k)]
    F += [[ix[a,f],ix[b,f],ix[b,e],ix[c,e],ix[c,d]]
          for a,b,c,d,e,f in combinations(range(n),6)]
    return E,ix,F

E,ix,F=instance(12,3)
types=[]
with Solver(name='cadical195',bootstrap_with=F) as s:
    while s.solve():
        M=s.get_model()[:len(E)]
        A=nx.Graph()
        A.add_nodes_from(range(12))
        A.add_edges_from(e for i,e in enumerate(E) if M[i]>0)
        for H in types:
            if nx.is_isomorphic(A,H): break
        else:
            types.append(A)
        s.add_clause([-v for v in M])
print("unordered neighbourhood types at degree 12:",
      [(H.number_of_edges(),sorted(dict(H.degree()).values())) for H in types],flush=True)

# Enumerate unordered candidates on 19 rooted at a degree-12 vertex.
# Its 12 red neighbours induce one of the computed types. The remaining
# six vertices induce one of the 156 unlabelled graphs on six vertices.
# Check necessary order-independent conditions before trying any ordering.
# Keep three-valued SAT outcomes separate.
Bs=[H for H in nx.graph_atlas_g() if len(H)==6 and
    0<H.number_of_edges() and nx.graph_clique_number(H)<=3] if hasattr(nx,"graph_clique_number") else [
    H for H in nx.graph_atlas_g() if len(H)==6 and H.number_of_edges()
    and max(map(len,nx.find_cliques(H)))<=3]
E,ix,_=instance(19,4)
def edge(a,b): return ix[min(a,b),max(a,b)]
def build(A,B):
    # Core 0..11, B 12..17, root 18.
    fixed={}
    for a,b in E:
        if b==18: fixed[ix[a,b]]=a<12
        elif b<12: fixed[ix[a,b]]=A.has_edge(a,b)
        elif a>=12: fixed[ix[a,b]]=B.has_edge(a-12,b-12)
    F=[]
    def clause(lits):
        unknown=[]
        for v in lits:
            if abs(v) not in fixed: unknown.append(v)
            elif fixed[abs(v)]==(v>0): return
        F.append(unknown)
    # Reject red K4 and blue K6, both independently of vertex order.
    for T in combinations(range(19),4):
        clause([-edge(a,b) for a,b in combinations(T,2)])
    # A blue clique crossing A and B cannot contain the root. Generate
    # just the pairs of blue cliques of the necessary sizes.
    for i in range(1,6):
        AA=[T for T in combinations(range(12),i) if not A.subgraph(T).number_of_edges()]
        BB=[T for T in combinations(range(6),6-i) if not B.subgraph(T).number_of_edges()]
        for X in AA:
            for Y in BB:
                clause([edge(a,b+12) for a in X for b in Y])
    if max(map(len,nx.find_cliques(nx.complement(B))))>=5:
        # Root BLUE to all of B; five in B plus root is blue K6.
        return None
    top=len(E)
    def bound(lits,lo,hi):
        nonlocal top
        for vals,m in ((lits,hi),([-z for z in lits],len(lits)-lo)):
            if m<0: F.append([])
            elif m<len(vals):
                q=CardEnc.atmost(vals,m,top_id=top,encoding=EncType.seqcounter)
                top=q.nv; F.extend(q.clauses)
    cross=[i for i in ix.values() if i not in fixed]
    bound(cross,105-sum(fixed.values()),len(cross))
    for a in range(18):
        incident=[edge(a,b) for b in range(19) if b!=a]
        deg=sum(fixed.get(i,False) for i in incident)
        bound([i for i in incident if i not in fixed],0,12-deg)
    return F
# Cache blue independent subsets for subsequent runs if desired; limit
# this diagnostic to a bounded, explicitly counted sample of type pairs.
t=monotonic()
Bs.sort(key=lambda H:(abs(H.number_of_edges()-5),H.number_of_edges()))
stats=Counter(); example=None
for B in Bs:
    for i,A in enumerate(types):
        if monotonic()-t>165: break
        F=build(A,B)
        if F is None: stats['blue clique at root']+=1; continue
        with Solver(name='cadical195',bootstrap_with=F) as s:
            s.conf_budget(10000)
            r=s.solve_limited()
            stats[str(r)]+=1
            if r is True and example is None:
                example=(i,list(B.edges()))
    if monotonic()-t>165: break
print("19 rooted type pairs",len(types)*len(Bs),"sample outcomes",dict(stats),
      "first graph pair surviving necessary constraints",example,flush=True)
```
