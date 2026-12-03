```python
from itertools import combinations
from collections import Counter
from fractions import Fraction
import time
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2

def edge(u,v):
    return min(u,v),max(u,v)

faces = [(p,i,(i+1)%6) for p in (6,7) for i in range(6)]
core = sorted({edge(a,b) for F in faces for a,b in combinations(F,2)})
mid = {e:i+8 for i,e in enumerate(core)}
T = nx.Graph()
for (a,b),z in mid.items():
    T.add_edges_from([(a,z),(b,z)])
for F in faces:
    T.add_edges_from(combinations([mid[edge(a,b)] for a,b in combinations(F,2)],2))
E = sorted(edge(a,b) for a,b in T.edges)
idx = {e:i for i,e in enumerate(E)}
def cycles(h):
    out = []
    def walk(P):
        if len(P)==h:
            if P[-1] in T[P[0]] and P[1]<P[-1]:
                out.append(tuple(idx[edge(a,b)] for a,b in zip(P,P[1:]+P[:1])))
            return
        for u in T[P[-1]]:
            if u>P[0] and u not in P:
                walk(P+[u])
    for u in range(26):
        walk([u])
    return out
tri,pent = cycles(3),cycles(5)

def orbits(P):
    seen=set()
    O=[]
    for i in range(len(P)):
        if i not in seen:
            row=[]
            j=i
            while j not in seen:
                row.append(j)
                seen.add(j)
                j=P[j]
            O.append(row)
    return O

def maximal(t,F):
    # Maximal independent sets of the hypergraph of forbidden orbit triples.
    cnf=[[-(x+1) for x in C] for C in F]
    aux={}
    for x in range(t):
        clause=[x+1]
        for C in F:
            if x not in C:
                continue
            R=tuple(sorted(C-{x}))
            if not R:
                clause=None
                break
            if len(R)==1:
                clause.append(R[0]+1)
                continue
            if R not in aux:
                z=aux[R]=t+len(aux)+1
                cnf.extend([[-z,y+1] for y in R])
            clause.append(aux[R])
        if clause is not None:
            cnf.append(clause)
    out=[]
    with Solver(name='g4',bootstrap_with=cnf) as sol:
        while sol.solve():
            M=set(sol.get_model())
            out.append(sum(1<<i for i in range(t) if i+1 in M))
            sol.add_clause([-(i+1) for i in range(t) if i+1 in M])
    return out

def minrepair(C,c):
    if not C:
        return 0,[]
    w=WCNF()
    for R in C:
        w.append([i+1 for i in R])
    for i in sorted(set().union(*C)):
        w.append([-(i+1)],weight=int(c[i]))
    with RC2(w,solver='g4') as opt:
        M=set(opt.compute())
        S=[i for i in range(len(c)) if i+1 in M]
        assert sum(c[i] for i in S)==opt.cost and all(any(i in S for i in R) for R in C)
        return opt.cost,S

def solve(step,seconds):
    start=time.monotonic()
    P=[(i+step)%6 for i in range(6)]+[6,7]
    P += [mid[edge(P[a],P[b])] for a,b in core]
    V=orbits(P)
    O=orbits([idx[edge(P[a],P[b])] for a,b in E])
    t=len(O)
    o={i:j for j,R in enumerate(O) for i in R}
    v={i:j for j,R in enumerate(V) for i in R}
    sizes=np.array(list(map(len,V)))
    F=set(frozenset(o[i] for i in C) for C in tri)
    mx=maximal(t,F)
    print("rotation step,vertex/edge orbits,maximal invariant triangle-free selections:",
          step,len(V),t,len(mx),flush=True)
    pm=[(sum(1<<j for j in set(o[i] for i in C)),C) for C in pent]
    hist=Counter()
    survivors=[]
    seen=set()
    stack=list(sorted(mx))
    best=None
    maxi=set(mx)
    boundhist=Counter()
    while stack and time.monotonic()-start<seconds:
        mask=stack.pop()
        if mask in seen:
            continue
        seen.add(mask)
        B=nx.Graph()
        B.add_nodes_from(range(26))
        B.add_edges_from(E[i] for j,R in enumerate(O) if mask>>j&1 for i in R)
        profiles=set()
        for I in nx.find_cliques(nx.complement(B)):
            a=[0]*len(V)
            for i in I:
                a[v[i]]+=1
            profiles.add(tuple(a))
        L=np.array(sorted(profiles),dtype=int)
        # Maximize 2*p(V)-5*A after averaging p over the rotation group.
        # This upper-bounds even completely asymmetric p on invariant B.
        opt=linprog(np.r_[-2*sizes,5], A_ub=np.c_[L,-np.ones(len(L))],
                    b_ub=np.zeros(len(L)),bounds=[(1,2)]*len(V)+[(0,None)],method='highs')
        assert opt.success
        # The numerical LP is used solely to suggest a probability distribution.
        # Rotate one independent set having each profile uniformly. Its inclusion
        # probability at a vertex of orbit j is L[i,j]/sizes[j].
        den=10**6
        pr=np.maximum(0,np.rint(-opt.ineqlin.marginals*den/5)).astype(np.int64)
        pr[np.argmax(pr)]+=den-int(pr.sum())
        assert min(pr)>=0 and pr.sum()==den
        coeff=2*den*sizes-5*(pr@L)
        upper=int((coeff+np.maximum(0,coeff)).sum()//den)
        if mask in maxi:
            boundhist[upper]+=1
        if upper<=0:
            hist["entire downward cone pruned"]+=1
            continue
        C=[R for M,R in pm if M&mask==M]
        D,S=minrepair(C,[1]*len(E))
        A=int(L.sum(axis=1).max())
        unit=52-5*A-D
        if best is None or unit>best[0]:
            best=(unit,mask,A,D,S)
        if upper>D:
            survivors.append((mask,upper,D,A))
        else:
            hist["exact unit price excludes all binary weights here"]+=1
        for j in range(t):
            if mask>>j&1:
                stack.append(mask^(1<<j))
    print("step, LP nodes visited, max seeds visited, certified max-seed score upper histogram:",
          step,len(seen),len(seen&maxi),sorted(boundhist.items()),flush=True)
    print("prunings:",dict(hist),"exhausted",not stack,
          "unresolved distinct nodes with upper>D",len(survivors),
          "first 20 (orbit mask,upper,D0,A0)",survivors[:20],flush=True)
    print("edge orbits in lex ambient edge indices",O,flush=True)
    if best:
        unit,mask,A,D,S=best
        print("best unit among positive-upper nodes (margin,mask,A,D,stretched endpoint pairs)",
              unit,mask,A,D,[E[i] for i in S],flush=True)
    if not survivors:
        return
    # Also test nonuniform terminal weights, for the most promising surviving
    # seed. Enumerate every rotation-invariant binary weight; the minimum-cost
    # repair itself is allowed to break the symmetry.
    mask,upper,D0,A0=max(survivors,key=lambda z:z[1]-z[2])
    C=[R for M,R in pm if M&mask==M]
    B=nx.Graph()
    B.add_nodes_from(range(26))
    B.add_edges_from(E[i] for j,R in enumerate(O) if mask>>j&1 for i in R)
    inds=list(nx.find_cliques(nx.complement(B)))
    record=None
    for h in range(1<<len(V)):
        p=[1+((h>>v[i])&1) for i in range(26)]
        A=max(sum(p[i] for i in I) for I in inds)
        score=2*sum(p)-5*A
        if record and score-D0<=record[0]:
            continue
        D,S=minrepair(C,[min(p[a],p[b]) for a,b in E])
        if record is None or score-D>record[0]:
            record=(score-D,[i for i in range(26) if p[i]==2],A,D,[E[i] for i in S])
    print("all orbit-binary weights completed on mask",mask,"best (margin,heavy,A,D,F)",
          record,flush=True)

solve(1,45)
solve(2,175)
```
