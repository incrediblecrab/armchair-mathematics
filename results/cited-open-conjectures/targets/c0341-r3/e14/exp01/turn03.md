```python
import itertools as it
from collections import Counter, defaultdict
import networkx as nx
import numpy as np
from pysat.solvers import Solver

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
U = (1<<30)-1
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
AUT = [[1<<ix[tuple(sorted((a[u],a[v])))] for u,v in E]
       for a in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
inc = [sum(1<<i for i,e in enumerate(E) if v in e) for v in range(12)]
def reps():
    level = [0]
    for d in range(1,7):
        seen, new = set(), []
        for s in level:
            for i in bits(U^s):
                t = s | 1<<i
                if t in seen: continue
                inds = list(bits(t))
                orb = {sum(row[j] for j in inds) for row in AUT}
                seen.update(orb)
                if any((m&t).bit_count()>2 for m in inc): continue
                H = nx.Graph([E[j] for j in inds])
                if nx.is_bipartite(H): new.append(min(orb))
        level = sorted(new)
        if d>=5:
            yield d,[s for s in level if not nx.is_connected(nx.Graph([E[j] for j in bits(s)]))]
def induced():
    C = set()
    def visit(P):
        for w in G[P[-1]]:
            if w<=P[0] or w in P or any(G.has_edge(w,u) for u in P[1:-1]): continue
            Q = P+[w]
            if len(Q)>=3 and G.has_edge(w,Q[0]):
                C.add(tuple(sorted(ix[tuple(sorted(e))] for e in zip(Q,Q[1:]+Q[:1]))))
            elif len(Q)<7: visit(Q)
    for v in G: visit([v])
    return sorted(C,key=lambda I:(len(I),I))
# A chord splits any short odd cycle into two odd cycles using complementary
# chord paths. Their lengths sum to <18, so at least one is still short.
C = induced()
def compositions(n,k):
    if k==1:
        if n>=1: yield (n,)
    else:
        for j in range(1,n-k+2):
            for r in compositions(n-j,k-1): yield (j,)+r
def X(i,l): return i*3+l
def patterns(I):
    tab = defaultdict(set)
    lab = {1:4,2:1,3:3,4:2,5:2}
    for n in (3,5,7):
        for ls in compositions(n,len(I)):
            a = [lab[t] for t in ls]
            s = sum(1<<i for i,l in zip(I,a) if l==4)
            tab[s].add(tuple(X(i,l) for i,l in zip(I,a) if l!=4))
    return {s:sorted(v) for s,v in tab.items()}
tabs = [(sum(1<<i for i in I),patterns(I)) for I in C]
def find(s):
    J = list(bits(U^s))
    cl = []
    for i in J:
        t = [X(i,l) for l in (1,2,3)]
        cl.append(t)
        cl.extend([[-u,-v] for u,v in it.combinations(t,2)])
    why = {i:set() for i in J}
    for cm,tab in tabs:
        f = cm&s
        for term in tab.get(f,()): cl.append([-x for x in term])
        for i in bits(cm^f):
            why[i].update(tab.get(f|1<<i,()))
    with Solver(name='g4',bootstrap_with=cl) as sol:
        sol.set_phases([X(i,2) for i in J])
        if sol.solve(assumptions=[-X(i,3) for i in J]): status="no3"
        else:
            # Require every 3 to be blocked individually. A short odd cycle
            # cannot use a length-6 branch: at least two other branches remain.
            # Therefore changing MORE 3s to 4 cannot repair a failed promotion.
            z=90
            for i in J:
                if () in why[i]: continue
                block=[-X(i,3)]
                for term in sorted(why[i]):
                    z+=1
                    for x in term: sol.add_clause([-z,x])
                    block.append(z)
                sol.add_clause(block)
            if not sol.solve(): return "no absolute blocker",None
            status="blocked3"
        m=set(sol.get_model())
        return status,tuple(4 if s>>i&1 else next(l for l in (1,2,3) if X(i,l) in m) for i in range(30))
def og(p):
    D=np.full((24,24),100,dtype=np.int16); np.fill_diagonal(D,0)
    for (u,v),a in zip(E,p):
        for j in (0,1):
            for k,w in ((j,2*a),(1-j,9-2*a)):
                x,y=2*u+j,2*v+k
                D[x,y]=D[y,x]=w
    for i in range(24): D=np.minimum(D,D[:,i,None]+D[None,i,:])
    return int(min(D[2*i,2*i+1] for i in range(12)))
assert nx.check_planarity(G)[0] and len(AUT)==120
print("short induced cycles by length",Counter(map(len,C)),flush=True)
for d,L in reps():
    c=Counter(); ex={}; miss=[]; hist=Counter()
    for s in L:
        st,p=find(s); c[st]+=1
        if p is None: miss.append(s); continue
        assert og(p)==9
        for i in range(30):
            if p[i]==3: assert og(p[:i]+(4,)+p[i+1:])<=7
        hist[p.count(3)]+=1
        ex.setdefault(st,(s,''.join(map(str,p))))
    print(d,len(L),dict(c),"number of threes",dict(hist),"examples",ex,
          "first 20 missing",miss[:20],flush=True)
```
