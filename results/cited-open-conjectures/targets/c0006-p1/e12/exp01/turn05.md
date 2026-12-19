```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from math import comb
import numpy as np
from pysat.formula import IDPool
from pysat.solvers import Solver

start = monotonic()
N = 25
V = range(N)
P = IDPool()
S = Solver(name="m22")
add = S.add_clause

# Bag i is the union of two blue 7-cliques: the outgoing neighbours
# of anchor i+1 and the incoming neighbours of anchor i+2 (mod 3).
# Their intersection contains anchor i and all double attachments of
# this type. Writing its size as 7-t, each exclusive side has size t.
# The three bags are disjoint, hence sum(t)<=4.
@lru_cache(None)
def pathidx(n):
    return np.asarray([[q[i] for i in (0,7,1,6,2,5,3,4)]
                       for q in combinations(range(n),8)],dtype=np.intp)

bagwords = []
bagstats = []
for t in range(5):
    m = 7+t
    if t == 0:
        bagwords.append((1,)*7)
        bagstats.append((1,1))
        continue
    paths = pathidx(m)
    good = 0
    tried = 0
    for ls in combinations(range(m),t):
        rem = sorted(set(range(m))-set(ls))
        for rs in combinations(rem,t):
            w = np.ones(m,dtype=np.int8)
            w[list(ls)] = 2
            w[list(rs)] = 3
            # Give every L-R edge red first; all other edges are
            # necessarily blue. A surviving path is unconditional.
            u,z = w[paths[:,:-1]],w[paths[:,1:]]
            possible_red = ((u==2)&(z==3)) | ((u==3)&(z==2))
            tried += 1
            if possible_red.any(axis=1).all():
                bagwords.append(tuple(map(int,w)))
                good += 1
    bagstats.append((good,tried))

# Star projection, in physical order; 3 denotes the centre.
# Its 14 red neighbours are seven outgoing and seven incoming.
starwords = []
paths = pathidx(14)
for xx in combinations(range(14),7):
    x = set(xx)
    if any(2*sum(j in x for j in range(i))<i for i in range(1,15)):
        continue
    w = tuple(1 if i in x else 2 for i in range(14))
    for cut in range(15):
        order = np.array(list(range(cut,14))+list(range(cut)),dtype=np.intp)
        u,z = order[paths[:,:-1]],order[paths[:,1:]]
        a,b = np.minimum(u,z),np.maximum(u,z)
        out = np.asarray(w)
        if ((out[a]==1)&(out[b]==2)).any(axis=1).all():
            starwords.append(w[cut:]+(3,)+w[:cut])
assert len(set(starwords))==188
print("bag languages (accepted,tested) t=0..4",bagstats,
      "star words",len(starwords),flush=True)

# Minimized acyclic DFA for a projected word. Symbol 0 skips the
# host vertex. All six DFAs read the very same 25 physical ranks.
def automaton(words):
    trie=[{}]
    finals=set()
    for w in words:
        at=0
        for c in w:
            if c not in trie[at]:
                trie[at][c]=len(trie)
                trie.append({})
            at=trie[at][c]
        finals.add(at)
    nodeid={}
    equiv={}
    graph=[]
    for i in range(len(trie)-1,-1,-1):
        key=(i in finals,tuple(sorted((c,nodeid[j]) for c,j in trie[i].items())))
        if key not in equiv:
            equiv[key]=len(graph)
            graph.append((key[0],dict(key[1])))
        nodeid[i]=equiv[key]
    return graph,nodeid[0]

BA=automaton(bagwords)
SA=automaton(starwords)
print("DFA states bag/star",len(BA[0]),len(SA[0]),flush=True)

def exactly_one(xs):
    add(xs)
    for a,b in combinations(xs,2): add([-a,-b])

# Named types: neutral; common, exclusive-L, exclusive-R, or the
# marked common vertex (anchor) in one of the three bags.
types=[(-1,0)]+[(r,z) for r in range(3) for z in (1,2,3,4)]
X=[[P.id() for _ in types] for v in V]
for row in X: exactly_one(row)
mark=[[X[v][types.index((r,4))] for v in V] for r in range(3)]
for row in mark: exactly_one(row)
for r in (0,1):
    for i in V:
        add([-mark[r][i]]+mark[r+1][i+1:])

def baglabel(r,typ):
    h,z=typ
    return (1 if z==4 else z) if h==r else 0
def starlabel(r,typ):
    h,z=typ
    if h==r and z==4: return 3
    if h==(r-1)%3 and z in (1,2,4): return 1
    if h==(r-2)%3 and z in (1,3,4): return 2
    return 0

def project(r,fun,aut):
    graph,root=aut
    active={root:None}
    labels=[]
    for v in V:
        lab=[P.id() for _ in range(4)]
        labels.append(lab)
        for t,typ in enumerate(types): add([-X[v][t],lab[fun(r,typ)]])
        exactly_one(lab)
        nxt={}
        def target(j):
            if j not in nxt: nxt[j]=P.id()
            return nxt[j]
        for j,q in active.items():
            pre=[-q] if q is not None else []
            add(pre+[-lab[0],target(j)])
            for c in (1,2,3):
                if c in graph[j][1]:
                    add(pre+[-lab[c],target(graph[j][1][c])])
                else:
                    add(pre+[-lab[c]])
        active=nxt
    for j,q in active.items():
        if not graph[j][0]: add([-q])
    return labels

bags=[project(r,baglabel,BA) for r in range(3)]
stars=[project(r,starlabel,SA) for r in range(3)]
# Activation literals let us distinguish projection SAT from full SAT.
full=P.id()
R=[[0]*N for _ in V]
for i,j in combinations(V,2): R[i][j]=R[j][i]=P.id()
for r in range(3):
    left=[]; right=[]
    for i in V:
        for cls,labels in ((left,(1,2)),(right,(1,3))):
            q=P.id()
            for c in labels: add([-bags[r][i][c],q])
            add([-q]+[bags[r][i][c] for c in labels])
            cls.append(q)
    for i,j in combinations(V,2):
        e=R[i][j]
        for cl in (left,right): add([-cl[i],-cl[j],-e])
        for a,b in ((i,j),(j,i)):
            for k in (1,2): add([-mark[r][a],-stars[r][b][k],e])
            add([-mark[r][a],-stars[r][b][0],-e])
    # Red between two of the centre's red neighbours must go from X
    # to Y in the cyclic scan starting just after that centre.
    for i,j in combinations(V,2):
        mid=P.id()
        for v in range(i+1,j): add([-mark[r][v],mid])
        add([-mid]+mark[r][i+1:j])
        add([-stars[r][i][1],-stars[r][j][2],-mid,-R[i][j]])
        add([-stars[r][i][2],-stars[r][j][1],mid,-R[i][j]])

# Mandatory attachments and class edges already propagate in the
# projection. Enable all remaining ordered constraints for a full solve.
for a,b,c,d in combinations(V,4):
    add([-full,-R[a][b],-R[b][c],-R[c][d],-R[a][d]])
prev={(i,j):-R[i][j] for i,j in combinations(V,2)}
for t in range(2,8):
    cur={}
    for f in V:
        line=([(i,f) for i in range(f)] if t%2==0 else
              [(f,j) for j in range(N-1,f,-1)])
        seen=0
        for e in line:
            if seen:
                clause=[-seen,R[e[0]][e[1]]]
                if t==7: add(clause+[-full])
                else:
                    cur[e]=P.id()
                    add(clause+[cur[e]])
            if e in prev:
                if not seen: seen=prev[e]
                else:
                    z=P.id()
                    add([-prev[e],z]); add([-seen,z]); seen=z
    prev=cur

def certify(model):
    pos={x for x in model if x>0}
    red=[[q in pos for q in row] for row in R]
    rc=sum(red[a][b] and red[b][c] and red[c][d] and red[d][a]
           for a,b,c,d in combinations(V,4))
    bc=sum(not(red[a][h] or red[b][h] or red[b][g] or red[c][g] or
               red[c][f] or red[d][f] or red[d][e])
           for a,b,c,d,e,f,g,h in combinations(V,8))
    mask=sum(1<<j for j,(a,b) in enumerate(combinations(V,2)) if red[a][b])
    print("red mask lex pairs bit 0 first",hex(mask),"MC4",rc,comb(N,4),
          "standard AP8",bc,comb(N,8),flush=True)
    assert rc==bc==0

def gap(t):
    a,b,c=t
    return max(b-a-1,c-b-1,24-c+a)
def cube(t):
    return [mark[r][i] for r,i in enumerate(t)]
Ts=sorted(combinations(V,3),key=lambda t:(-gap(t),t))
closed=set()
compatible=set()
print("vars",P.top,"clauses",S.nof_clauses(),"setup",round(monotonic()-start,2),flush=True)
for T in Ts:
    a,b,c=T
    if sum(min(6,22-h) for h in (b-a-1,c-b-1,24-c+a))<14:
        closed.add(T)
        add([-x for x in cube(T)])
for budget in (300,1500,8000):
    for T in Ts:
        if monotonic()-start>128: break
        if T in closed or T in compatible: continue
        S.conf_budget(budget)
        ans=S.solve_limited(assumptions=[-full]+cube(T))
        if ans is False:
            closed.add(T)
            # full occurs only negatively in the base clauses: a
            # contradiction with full disabled remains valid with it enabled.
            add([-x for x in cube(T)])
        elif ans is True: compatible.add(T)
    print("six-word projection",budget,"excluded",len(closed),"compatible",
          len(compatible),"unknown",2300-len(closed)-len(compatible),
          "seconds",round(monotonic()-start,1),flush=True)
    if len(closed)+len(compatible)==2300 or monotonic()-start>128: break
print("projection exclusions by largest gap",sorted(Counter(map(gap,closed)).items()),flush=True)
extra=set()
found=False
for budget in (350,1800,8000,40000):
    for T in Ts:
        if monotonic()-start>265: break
        if T in closed or T in extra: continue
        S.conf_budget(budget)
        ans=S.solve_limited(assumptions=[full]+cube(T))
        if ans is True:
            print("SAT triangle 1-based",tuple(x+1 for x in T),flush=True)
            certify(S.get_model())
            found=True
            break
        if ans is False:
            extra.add(T)
            add([-full]+[-x for x in cube(T)])
    print("full search",budget,"additional UNSAT",len(extra),"unexcluded",
          2300-len(closed)-len(extra),"conflicts",S.accum_stats()["conflicts"],
          "seconds",round(monotonic()-start,1),flush=True)
    if found or len(extra)+len(closed)==2300 or monotonic()-start>265: break
print("additional exclusions by largest gap",sorted(Counter(map(gap,extra)).items()))
S.delete()
```
