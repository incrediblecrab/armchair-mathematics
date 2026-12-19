```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import ceil, lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

roots13 = [
"06 08 0c 12 19 1a 1b 1c 23 27 2a 2b 34 37 3b 45 4b 56 59 69 6c 78 7a 8a 9c",
"06 08 0c 12 19 1a 1c 23 27 2a 34 37 3b 45 4b 56 59 69 6c 78 7a 7b 8a 8b 9c",
"06 08 0b 0c 12 19 1a 1c 23 27 2a 34 37 3b 45 4b 56 59 69 6c 78 7a 8a 8b 9c",
"01 06 08 09 0c 12 18 19 1b 27 28 2b 34 3a 3b 3c 45 4b 56 59 69 6c 78 7a ac",
"01 06 08 09 0c 12 18 19 23 27 28 34 37 3b 45 4b 56 59 69 6c 78 7a 7b ab ac",
"06 08 0a 0c 12 18 19 1c 23 27 28 34 37 3b 45 4b 56 59 69 6c 7a 7b 8a 9c ab",
"06 08 0a 0c 12 13 19 1b 23 27 2b 34 37 45 4a 56 59 69 6c 78 7a 8a 8c 9b bc"]
roots14 = [
"03 06 08 09 19 1b 1c 1d 27 28 2a 2b 34 37 3a 45 46 4d 56 59 5d 69 78 7a 8b ac bc cd",
"03 08 0b 0c 12 14 19 1d 27 28 2a 37 3a 3d 45 4b 4d 56 59 5b 69 6b 6c 78 7a 8c 9c ad",
"01 03 04 06 08 12 19 1b 1d 27 28 2b 37 38 3a 45 46 4c 56 59 5d 69 78 7b 9d ab ac cd",
"04 06 09 0a 0c 13 15 1b 1d 28 29 2b 34 37 3b 45 46 4c 56 5d 6d 78 7a 7c 89 8a 9d ac",
"06 08 0a 0c 12 14 19 1a 27 28 2d 37 3b 3c 3d 45 49 4d 56 59 5b 6a 6b 78 7d 8c 9a bc"]

def oddcycles(G,E):
    ei = {e:i for i,e in enumerate(E)}
    out = []
    def visit(path,mask):
        u = path[-1]
        for v in G[u]:
            if v==path[0] and len(path)>=3 and len(path)%2 and path[1]<u:
                out.append(tuple(sorted(ei[tuple(sorted(e))] for e in zip(path,path[1:]+[v]))))
            elif v>path[0] and not mask & (1<<v):
                visit(path+[v],mask | (1<<v))
    for v in G:
        visit([v],1<<v)
    out.sort(key=lambda c:(len(c),c))
    return out

def integer_opt(k,C,m,lower,upper):
    # Unary x_e<=k suffices: the largest demand is k on a triangle.
    # A returned SAT model is independently checked on every odd cycle.
    clauses = [[-(k*i+j+1),k*i+j] for i in range(m) for j in range(1,k)]
    top = k*m
    for c in C:
        need = k+(3-len(c))//2
        if need<=0:
            break
        ids = [k*i+j for i in c for j in range(1,min(k,need)+1)]
        enc = CardEnc.atleast(lits=ids,bound=need,top_id=top,encoding=EncType.seqcounter)
        clauses.extend(enc.clauses)
        top = max(top,enc.nv)
    for X in range(lower,upper+1):
        cap = CardEnc.atmost(lits=list(range(1,k*m+1)),bound=X,top_id=top,
                             encoding=EncType.seqcounter)
        with Solver(name='g4',bootstrap_with=clauses+cap.clauses) as solver:
            if not solver.solve():
                continue
            pos = {j for j in solver.get_model() if 1<=j<=k*m}
            x = [sum(k*i+j in pos for j in range(1,k+1)) for i in range(m)]
            assert sum(x)==X
            og = min(len(c)+2*sum(x[i] for i in c) for c in C)
            assert og>=2*k+3
            return X,x,og
    raise AssertionError((k,lower,upper))

def run(n,j,s):
    E = sorted(tuple(int(x,16) for x in t) for t in s.split())
    G = nx.Graph(E)
    m = len(E)
    assert len(G)==n and nx.check_planarity(G)[0] and all(u<v for u,v in E)
    P = [(1<<u)|(1<<v) for u,v in E]
    a = max(b.bit_count() for b in range(1<<n) if all(b&p!=p for p in P))
    d = n-2*a
    tau,b = min((sum((b&p).bit_count()!=1 for p in P),b) for b in range(1<<(n-1)))
    add = tuple(i for i,p in enumerate(P) if (b&p).bit_count()!=1)
    C = oddcycles(G,E)
    assert all(len(set(c)&set(add))%2 for c in C)
    lengths = np.array([len(c) for c in C],dtype=int)
    J = csc_matrix((np.ones(int(lengths.sum())),np.concatenate(C),
                    np.r_[0,np.cumsum(lengths)]),shape=(m,len(C)))
    # Full-slope dual: maximize the constant term subject to packing tau
    # odd cycles fractionally with each edge used at most once. This
    # proves X >= tau*k + sum_C y_C*(3-|C|)/2 simultaneously for all k.
    lp = linprog(lengths,A_ub=J,b_ub=np.ones(m),
                 A_eq=np.ones((1,len(C))),b_eq=[tau],bounds=(0,None),method="highs")
    assert lp.success
    y = [(C[t],Fraction(float(v)).limit_denominator(100000))
         for t,v in enumerate(lp.x) if v>1e-8]
    loads = [sum((v for c,v in y if i in c),Fraction(0)) for i in range(m)]
    assert all(v>=0 for c,v in y) and sum(v for c,v in y)==tau and max(loads)<=1
    intercept = sum(v*((3-len(c))//2) for c,v in y)
    lb = ceil(intercept)
    stats = []
    best = None
    # The upper bound from any previous optimum increases by exactly tau
    # per k-step. The first match to the certified lower line settles all
    # subsequent k; never extrapolate from a run of equal observed gaps.
    for k in range(2,7):
        upper = k*tau if best is None else best+tau
        X,x,og = integer_opt(k,C,m,max(0,k*tau+lb),upper)
        best = X
        A,W = a+X,n+2*X
        stats.append((k,X,og,k*W-(2*k+1)*A))
        if X==k*tau+lb:
            break
    solved = best==stats[-1][0]*tau+lb
    print((n,j),"a,d,tau",a,d,tau,"odd core cycles",len(C),
          "packing intercept",str(intercept),"denominator",lcm(*(v.denominator for c,v in y)),
          "(k,min X,odd girth,kW-(2k+1)A)",stats,
          "all subsequent k exact",solved,flush=True)
    if n==14 and j in (1,2):
        print("rebuild",s,"k",stats[-1][0],"x",x,"increment",add,
              "packing (cycle edge indices,weight)",
              [(c,str(v)) for c,v in y],flush=True)

for n,roots in ((14,roots14),(13,roots13)):
    for j,s in enumerate(roots,1):
        run(n,j,s)
```
