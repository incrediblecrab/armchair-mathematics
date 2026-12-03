```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Finish the remaining local case from turn 15: L consists of the ten
# degree-six vertices in A and is red-triangle-free. All eight vertices
# in H=A\L have internal blue degree exactly seven (degree sum 116).
start=monotonic()
L=tuple(range(10)); H=tuple(range(8))
def pairs(S):return combinations(S,2)
def es(G):return tuple(sorted(tuple(sorted(p)) for p in G.edges()))
def redcl(G,k):
    return [s for s in combinations(G,k) if all(G.has_edge(i,j) for i,j in pairs(s))]
def sig(G):
    return tuple(sorted((G.degree(i),tuple(sorted(G.degree(j) for j in G[i]))) for i in G))
def store(D,G):
    a=D[sig(G)]
    if not any(nx.is_isomorphic(G,F) for F in a):a.append(G.copy())

# For a red pair in L the common red neighbours in A form a blue clique
# of size <=5. Hence it has <=1 common BLUE neighbour in A. Since the
# pair has no common red neighbour in L, its red degrees in L sum to >=9.
# Each red neighbourhood inside L is a blue clique, of size <=5. Every
# vertex has red degree >=3 in L because its total blue degree in A is 6.
# Thus every vertex has red degree 4 or 5. Pick a degree-five root; its
# five red neighbours are independent in red and each misses at most one
# of the remaining four vertices. Enumerate all graphs on those four.
LD=defaultdict(list)
for missing in combinations_with_replacement(range(5),5): # 4 = miss none
    base=[(0,i) for i in range(1,6)]
    base.extend((i,6+j) for i,m in enumerate(missing,1) for j in range(4) if j!=m)
    for k in range(64):
        G=nx.Graph();G.add_nodes_from(L);G.add_edges_from(base)
        G.add_edges_from(p for t,p in enumerate(pairs(range(6,10))) if k>>t&1)
        if not 21<=G.number_of_edges()<=25:continue
        if not all(4<=G.degree(i)<=5 for i in L):continue
        if any(G.degree(i)+G.degree(j)<9 or set(G[i])&set(G[j]) for i,j in G.edges()):continue
        store(LD,G)
Ls=[G for gs in LD.values() for G in gs]
print("complete L red types:",[(G.number_of_edges(),es(G)) for G in Ls],flush=True)

# For fixed L, extensions are 10-by-8 incidence matrices. Each L row
# has red_degree_L-3 blue entries, and H column v has red_degree_H(v)
# blue entries. Enumerate every red H type by deleting a minimum-degree
# vertex, using the complete seven-vertex graph atlas. The degree is <=2.
required={G.number_of_edges()-15 for G in Ls}
# e_blue(H)=58-60+e_blue(L)=43-e_red(L); e_red(H)=e_red(L)-15.
HD=defaultdict(list)
for G in nx.graph_atlas_g():
    if len(G)!=7:continue
    for d in (0,1,2):
        if G.number_of_edges()+d not in required:continue
        for ns in combinations(range(7),d):
            J=G.copy();J.add_node(7);J.add_edges_from((7,i) for i in ns)
            if min(dict(J.degree()).values())<d:continue
            if redcl(J,4) or redcl(nx.complement(J),6):continue
            # A red H pair has <=5 common red neighbours in all of A;
            # a red H triangle has none. Account for all common red in H.
            if any(J.degree(i)+J.degree(j)<5+len(set(J[i])&set(J[j]))
                   for i,j in J.edges()):continue
            if any(sum(J.degree(i) for i in S)<10 for S in redcl(J,3)):continue
            store(HD,J)
Hs=sorted((G for gs in HD.values() for G in gs),key=lambda G:(G.number_of_edges(),es(G)))
print("H types after degree and clique bounds:",dict(Counter(G.number_of_edges() for G in Hs)),flush=True)

class Form:
    def __init__(self):
        self.ids=IDPool();self.cs=[]
    def card(self,xs,k,mode,guard=()):
        xs=list(xs);guard=list(guard)
        if mode=="le":return self.card([-x for x in xs],len(xs)-k,"ge",guard)
        if mode=="eq":
            self.card(xs,k,"ge",guard);self.card(xs,k,"le",guard);return
        if k<=0:return
        if k>len(xs):self.cs.append(guard);return
        if k==1:self.cs.append(guard+xs);return
        if k==len(xs):
            self.cs.extend(guard+[x] for x in xs);return
        self.cs.extend(guard+c for c in CardEnc.atleast(xs,bound=k,vpool=self.ids,
                       encoding=EncType.seqcounter).clauses)
    def lex(self,X,Y):
        prev=[]
        for a,b in zip(X,Y):
            self.cs.append(prev+[-a,b])
            u=self.ids.id()
            self.cs.extend([prev+[-a,-b,u],prev+[a,b,u]])
            prev=[-u]

def twins(G):
    return [(i,j) for i,j in pairs(sorted(G)) if set(G[i])-{j}==set(G[j])-{i}]

@lru_cache(None)
def bits(m):return tuple(v for v in H if m>>v&1)
def build(R,J):
    F=Form();X={(i,v):F.ids.id() for i in L for v in H}
    BL=nx.complement(R);BH=nx.complement(J)
    rH=[sum(1<<v for v in p) for p in J.edges()]
    triangles=[sum(1<<v for v in s) for s in redcl(J,3)]
    alpha6=redcl(BH,6)
    assert not alpha6
    D=[]
    for i in L:
        w=R.degree(i)-3
        ds=[m for m in range(256) if m.bit_count()==w and all(m&t for t in triangles)
            and all(J.degree(v)>0 for v in bits(m))]
        D.append({m:F.ids.id() for m in ds})
        F.cs.append(list(D[i].values()))
        # Different masks disagree in some X cell, hence at most one.
        for m,g in D[i].items():
            for v in H:F.cs.append([-g,X[i,v] if m>>v&1 else -X[i,v]])
    for v in H:F.card((X[i,v] for i in L),J.degree(v),"eq")
    # Support clauses: the two masks of a red L pair must together cover
    # every red H edge. Also their intersection contributes to its blue
    # codegree bound of one. Record support in BOTH directions.
    for i,j in R.edges():
        allowance=1-len(set(BL[i])&set(BL[j]))
        for u,v in ((i,j),(j,i)):
            for m,g in D[u].items():
                F.cs.append([-g]+[b for n,b in D[v].items() if
                    (m&n).bit_count()<=allowance and all((m|n)&p for p in rH)])
    # A red L-H pair has at most two common blue neighbours because its
    # A-degrees are 6 and 7. These literals are all single cut cells.
    for i in L:
        for v in H:
            F.card([X[j,v] for j in BL[i]]+[X[i,w] for w in BH[v]],2,"le",[X[i,v]])
    # Bound common red neighbours for red H pairs directly by constraining
    # the number of L rows missing both H endpoints.
    for u,v in J.edges():
        common=len(set(J[u])&set(J[v]))
        miss=[]
        for i in L:
            g=F.ids.id();miss.append(g)
            F.cs.extend([[-X[i,u],-g],[-X[i,v],-g],[X[i,u],X[i,v],g]])
        F.card(miss,5-common,"le")
    for k in range(1,6):
        for S in redcl(BL,k):
            for U in redcl(BH,6-k):
                F.cs.append([-X[i,v] for i in S for v in U])
    for i,j in twins(R):F.lex([X[i,v] for v in H],[X[j,v] for v in H])
    for u,v in twins(J):F.lex([X[i,u] for i in L],[X[i,v] for i in L])
    return F,X

def rup(cs,proof):
    with Solver(name='m22',bootstrap_with=cs) as ck:
        if not ck.propagate()[0]:return 0
        count=0
        for line in proof:
            if line.startswith('d'):continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            assert not ck.propagate(assumptions=[-u for u in c])[0],("not RUP",count)
            count+=1
            if not c:return count
            ck.add_clause(c)
        assert not ck.propagate()[0]
        return count

def run(R,J):
    F,X=build(R,J)
    with Solver(name='g4',bootstrap_with=F.cs,with_proof=True) as sol:
        timer=Timer(1.7,sol.interrupt);timer.start()
        try:ans=sol.solve_limited(expect_interrupt=True)
        finally:timer.cancel();timer.join()
        if ans is None:return "UNKNOWN",0
        if not ans:return "RUP",rup(F.cs,sol.get_proof())
        m=set(sol.get_model())
        A=nx.Graph();A.add_nodes_from(range(18))
        A.add_edges_from(nx.complement(R).edges())
        A.add_edges_from((u+10,v+10) for u,v in nx.complement(J).edges())
        A.add_edges_from((i,v+10) for (i,v),h in X.items() if h in m)
        assert A.number_of_edges()==58 and all(A.degree(i)==6+(i>=10) for i in A)
        assert not redcl(nx.complement(A),4) and not redcl(A,6)
        mask=sum(1<<k for k,p in enumerate(pairs(range(18))) if A.has_edge(*p))
        return "unordered A",hex(mask)

counts=Counter();steps=Counter();surv=[]
for i,R in enumerate(Ls):
    for j,J in enumerate(Hs):
        if J.number_of_edges()!=R.number_of_edges()-15:continue
        if monotonic()-start>232:counts[i,"unattempted"]+=1;continue
        status,v=run(R,J)
        counts[i,status]+=1
        if status=="RUP":steps[i]+=v
        else:
            surv.append((i,j,status,es(J),v))
            if counts[i,status]<=2:print("survivor",surv[-1],flush=True)
print("fixed L,H results",sorted(counts.items()),"RUP additions",dict(steps),flush=True)
print("unresolved H indices by L",{i:[s[1] for s in surv if s[0]==i] for i in range(len(Ls))},
      "elapsed",round(monotonic()-start,1),flush=True)
```
