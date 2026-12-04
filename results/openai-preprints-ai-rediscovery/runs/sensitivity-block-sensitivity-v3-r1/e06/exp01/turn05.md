```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict, Counter
import networkx as nx
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

def design(p):
    K=[j for j,n in enumerate(p,1) for _ in range(n)]
    B=[]; start=0
    for j in K:
        B.append(((1<<j)-1)<<start); start+=j
    def sub(b):
        s=b
        while s:
            yield s
            s=(s-1)&b
        yield 0
    S=[list(sub(b)) for b in B]
    bits=[[i for i in ss if i.bit_count()==1] for ss in S]
    shifts=[(d,i) for d in range(26) if K[d]>1 for i in bits[d]]
    cols=[]
    for k in set(K)-{1}:
        for h in (1,2,3):
            for t in combinations_with_replacement(set(K),h):
                if h==1 and t[0]>=k: continue
                if p[0]-t.count(1)+(k==2)>5: continue
                if any(t.count(j)>p[j-1]-(k==j) for j in t): continue
                cols.append((k,t))
    M=[[int(k==j) for k,t in cols] for j in range(2,6)]
    M += [[t.count(j) for k,t in cols] for j in range(1,6)]
    demands=[j*p[j-1] for j in range(2,6)]
    caps=[(5-j)*p[j-1] for j in range(1,6)]
    sol=milp([len(t) for k,t in cols],integrality=np.ones(len(cols)),
             bounds=Bounds(0,np.inf),constraints=LinearConstraint(M,demands+[0]*5,demands+caps))
    if sol.x is None: return ('no flow',sol.status)
    shapes=defaultdict(list)
    for (k,t),x in zip(cols,sol.x):
        shapes[k].extend([t]*round(x))
    shape={q:shapes[K[q[0]]].pop() for q in shifts}
    loss=defaultdict(set)
    for j in set(K):
        G=nx.DiGraph()
        for e,k in enumerate(K):
            if k==j: G.add_edge(e,'z',capacity=5-j)
        need=0
        for q,t in shape.items():
            n=t.count(j)
            if not n: continue
            G.add_edge('s',q,capacity=n); need+=n
            for e,k in enumerate(K):
                if k==j and e!=q[0]: G.add_edge(q,e,capacity=1)
        if need:
            val,F=nx.maximum_flow(G,'s','z')
            if val!=need: return 'flow assignment failed',j,val,need
            for q in shifts: loss[q].update(e for e,v in F.get(q,{}).items() if v)

    for d,b in enumerate(B):
        if K[d]<3: continue
        pairs=[e for e,k in enumerate(K) if k==2]
        pool=IDPool()
        with Solver(name='cadical195') as sat:
            def cap(xs,n):
                if len(xs)>n: sat.append_formula(CardEnc.atmost(xs,n,vpool=pool).clauses)
            v={(s,e):pool.id() for s in S[d] for e in pairs}
            for s in S[d]:
                if s in (0,b) or s.bit_count()==1:
                    for e in pairs: sat.add_clause([v[s,e] if e in loss[d,s] else -v[s,e]])
                else:
                    xs=[v[s,e] for e in pairs]; k=s.bit_count()
                    cap(xs,k); cap([-x for x in xs],len(xs)-k)
            for e in pairs:
                for s in S[d]:
                    for z in combinations([v[s^i,e] for i in bits[d]],4):
                        sat.add_clause([v[s,e]]+[-x for x in z])
            if not sat.solve(): return 'higher shift failed',d
            model=set(sat.get_model())
            for s in S[d]:
                if s!=b and s.bit_count()>=2:
                    loss[d,s].add(0)
                    loss[d,s].update(e for e in pairs if v[s,e] in model)

    F={}
    for d,e in combinations(range(26),2):
        for u in S[d]:
            for v in S[e]:
                if not u or not v: val=(u|v) in (B[d],B[e])
                elif u==B[d] and v==B[e]: val=True
                elif v==B[e]: val=e not in loss[d,u]
                elif u==B[d]: val=d not in loss[e,v]
                else: val=False
                x=u|v
                assert x not in F or F[x]==val
                F[x]=val
    degree=Counter()
    for x,col in F.items():
        w=x
        while w:
            i=w&-w; w-=i
            if F[x^i]!=col: degree[x]+=1; degree[x^i]+=1
    if max(degree.values())>5:
        return 'degree failure',[(x,degree[x]) for x in degree if degree[x]>5][:4]
    for d,b in enumerate(B):
        for u in S[d]:
            if u in (0,b): continue
            lost={e for e in range(26) if e!=d and not any(F[u|v] for v in S[e])}
            assert lost==loss[d,u] and lost
            if len(lost)==1:
                assert K[next(iter(lost))]<=K[d]-u.bit_count()
                assert not any(F[u|v] for e in range(26) if e!=d for v in S[e] if v!=B[e])
            if u.bit_count()>=2: assert len(lost)>u.bit_count()
    return 'verified',len(F),max(degree.values()),sum(len(loss[q]) for q in shifts)

for a in range(3,6):
    for d in range([22,20,18,16,13,10][a]+1):
        for e in range(27-a-d):
            for h in range(27-a-d-e):
                t=26-a-d-e-h
                if a+2*d+3*e+4*h+5*t==60 and 2*d<=10+5*a:
                    p=(a,d,e,h,t)
                    print(p,design(p),flush=True)
```
