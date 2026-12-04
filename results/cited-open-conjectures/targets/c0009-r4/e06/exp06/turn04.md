```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from math import comb
import random
import numpy as np
from pysat.solvers import Minisat22

def tile(sizes, rows):
    blocks = np.split(np.arange(sum(sizes)), np.cumsum(sizes)[:-1])
    rel = [np.array([[(m >> j) & 1 for j in range(len(blocks[i+1]))]
                     for m in r], dtype=bool) for i,r in enumerate(rows)]
    prod = rel[0]
    for r in rel[1:]:
        prod = prod @ r
    B = np.zeros((sum(sizes), sum(sizes)), bool)
    for i,j in combinations(range(len(blocks)),2):
        B[np.ix_(blocks[i],blocks[j])] = (
            rel[i] if j==i+1 else ~prod if (i,j)==(0,len(blocks)-1) else True)
    return B | B.T, blocks

def order(B, blocks, q, counts, sign, grouped, puncture):
    g = blocks[q].tolist()
    groups = {}
    for v in g:
        groups.setdefault(B[v].tobytes(), []).append(v)
    front = [v for k,s in zip(counts,groups.values()) for v in s[:k]]
    back = [v for k,s in zip(counts,groups.values()) for v in s[k:]]
    pieces = [front]+[blocks[(q+h)%len(blocks)].tolist()
                      for h in range(1,len(blocks))]+[back]
    if grouped:
        pieces = [sorted(s,key=lambda v:B[v].tobytes()) for s in pieces]
    else:
        pieces = [sorted(s) for s in pieces]
    if puncture:
        rng = random.Random(puncture)
        for s in pieces:
            rng.shuffle(s)
    return sum(pieces,[])[::sign]

def blue_pairs(B,p,q,b):
    Hs = []
    for t in (p,q):
        U = np.triu(B[np.ix_(t,t)],1)
        H = [np.eye(len(B),dtype=bool)]
        for _ in range(b-2):
            H.append(H[-1] @ U)
        assert not ((H[-1] @ U) & U).any()
        Hs.append(H)
    A,D = Hs
    G = np.kron(A[0],D[b-2].T)
    for h in range(1,b-1):
        G |= np.kron(A[h],D[b-2-h].T)
    G |= G.T.copy()
    return [[-int(i)-1,-int(j)-1] for i,j in zip(*np.triu(G,1).nonzero())]

def red_cnf(E,a,top):
    # L[k,i,j]: some k-vertex red path begins at i, then goes to the
    # right in [i,j]. R begins at j and goes left. Extending an interval
    # either leaves the old endpoint unused or uses its extreme edge.
    n=len(E)
    cnf=[]
    base={(i,j):True for i in range(n) for j in range(i,n)}
    L=R=base
    for k in range(2,a+1):
        l,r={},{}
        for width in range(k-1,n):
            for i in range(n-width):
                j=i+width
                x=E[i][j]
                red=not x if type(x) is bool else -x
                for cur,old,inner in ((l,l.get((i,j-1),False),R[i+1,j]),
                                      (r,r.get((i+1,j),False),L[i,j-1])):
                    if old is True or (inner is True and red is True):
                        val=True
                    elif red is False or inner is False:
                        val=old
                    else:
                        term=[z for z in (red,inner) if z is not True]
                        if k==a:
                            cnf.append([-z for z in term])
                            val=old
                        elif old is False and len(term)==1:
                            val=term[0]
                        else:
                            top+=1
                            val=top
                            cnf.append([-z for z in term]+[val])
                            if old is not False:
                                cnf.append([-old,val])
                    if k==a and val is True:
                        return [[]]
                    cur[i,j]=val
        L,R=l,r
    return cnf

def verify(E,a,b):
    n=len(E)
    @lru_cache(None)
    def inward(i,j,remaining):
        if E[i][j]: return 0
        if remaining==2: return 1
        return sum(inward(j,t,remaining-1)
                   for t in range(min(i,j)+1,max(i,j)))
    I=sum(inward(i,j,a) for i,j in combinations(range(n),2))
    R=sum(inward(j,i,a) for i,j in combinations(range(n),2))
    C=sum(all(E[s[k-1]][s[k]] for k in range(b))
          for s in combinations(range(n),b))
    return I,R,C

def run(B,blocks,a,b):
    n=len(B)
    full=tuple(Counter(B[v].tobytes() for v in blocks[0]).values())
    weak=(3,0) if n==19 else (2,0)
    spec=[(full,1,False,0),(full,-1,False,0),
          (weak,1,False,0),(weak,-1,False,0),
          (weak,1,True,0),(weak,-1,True,0),
          (full,1,False,47),(weak,-1,False,74)]
    P=[order(B,blocks,0,t,d,g,k) for t,d,g,k in spec]
    pairs=[(0,0),(2,3),(2,2),(4,5),(4,4),(0,1),(0,2),(1,3),
           (6,7),(7,7),(0,7),(1,6)]
    rng=random.Random(479+n)
    tail=[(i,j,c) for i,j in pairs for c in range(1,2*n)]
    rng.shuffle(tail)
    jobs=[(i,j,0) for i,j in pairs]+tail
    @lru_cache(None)
    def setup(i,j):
        p,q=P[i],P[j]
        E=[[False]*(2*n) for _ in range(2*n)]
        for u,v in combinations(range(2*n),2):
            if v<n: x=bool(B[p[u],p[v]])
            elif u>=n: x=bool(B[q[u-n],q[v-n]])
            else: x=u*n+v-n+1
            E[u][v]=E[v][u]=x
        return E,blue_pairs(B,p,q,b)
    count=Counter()
    per=Counter()
    deadline=monotonic()+126
    for i,j,c in jobs:
        if monotonic()>deadline: break
        E,clauses=setup(i,j)
        t=list(range(c,2*n))+list(range(c))
        F=[[E[u][v] for v in t] for u in t]
        red=red_cnf(F,a,n*n)
        if red==[[]]:
            ans='internal'
        else:
            with Minisat22(bootstrap_with=clauses+red) as s:
                s.conf_budget(18000)
                ok=s.solve_limited()
                ans={False:'UNSAT',True:'SAT',None:'budget'}[ok]
                if ok:
                    pos=set(s.get_model())
                    M=[[(v if type(v) is bool else v in pos) for v in row] for row in F]
                    cert=verify(M,a,b)
                    assert cert==(0,0,0)
                    print("WITNESS",a,b,"orders",P[i],P[j],"cut",c,
                          "cross masks in uncut tile orders",
                          [sum(1<<v for v in range(n) if u*n+v+1 in pos)
                           for u in range(n)],"certificate",cert,flush=True)
                    return
        count[ans]+=1
        per[i,j,ans]+=1
    print((a,b,2*n),"actual cut SAT",dict(count),"of",len(jobs),
          "by pair (UNSAT, internal, budget)",
          [(ij,tuple(per[ij[0],ij[1],s] for s in ('UNSAT','internal','budget')))
           for ij in pairs],flush=True)

for sizes,rows,a,b in [
    ([7,5,7],[[0,31,31,0,31,0,31],[85]*5],12,4),
    ([5]*4,[[16,31,16,31,31],[30,30,24,26,0],[31,13,13,13,13]],10,5)
]:
    B,blocks=tile(sizes,rows)
    run(B,blocks,a,b)
```
