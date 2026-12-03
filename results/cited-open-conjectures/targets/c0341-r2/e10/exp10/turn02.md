```python
from itertools import combinations, product
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
import networkx as nx
from pysat.solvers import Solver
from pysat.card import ITotalizer

# Batch certificate for the sign of the LP: if a repaired graph maps to C11,
# the eleven rotated 5-sets imply 5(W+2C) <= 11(M+C) for every seed weight.
# A C11 map is equivalent to orienting the sphere dual with divergences
# divisible by 11. Test this by the exact integral orientation cut criterion.
def edge(a,b):
    return (min(a,b),max(a,b))

def bd(p):
    return [edge(x,y) for x,y in zip(p,p[1:]+p[:1])]

def canon(p):
    return min(tuple(a[i:]+a[:i]) for a in (p,p[::-1]) for i in range(len(p)))

faces = []
for s in (0,1):
    polys = [list(range(38))]
    for i in (1,2,3):
        x=(-i+s)%38
        y=(x+9*i+1)%38
        p,=[p for p in polys if x in p and y in p]
        polys.remove(p)
        a,b=sorted((p.index(x),p.index(y)))
        polys.extend([p[a:b+1],p[b:]+p[:a+1]])
    faces.extend(polys if not s else [p[::-1] for p in polys])
faces.sort(key=canon)
owners=defaultdict(list)
for i,p in enumerate(faces):
    for e in bd(p):
        owners[e].append(i)
D=nx.Graph()
for e,(i,j) in sorted(owners.items()):
    D.add_edge(i,j,primal=e)

def lift(pair):
    path=nx.shortest_path(D,*pair)
    neg={D[x][y]["primal"] for x,y in zip(path,path[1:])}
    fs=[]
    for p in faces:
        t=sum(e in neg for e in bd(p))%2
        for start in range(2-t):
            s=start
            q=[]
            for _ in range(1+t):
                for i,x in enumerate(p):
                    q.append(x+38*s)
                    s^=edge(x,p[(i+1)%len(p)]) in neg
            assert s==start and len(set(q))==len(q)
            fs.append(q)
    own=defaultdict(list)
    for i,p in enumerate(fs):
        for e in bd(p):
            own[e].append(i)
    groups=defaultdict(list)
    for e,(i,j) in own.items():
        groups[edge(i,j)].append(e)
    assert 76-len(own)+len(fs)==2
    return fs,groups

def bits(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m^=t

def test(pair):
    fs,groups=lift(pair)
    d=len(fs)
    es=sorted(groups)
    adj=[0]*d
    u,v=np.array(es).T
    for a,b in es:
        adj[a]|=1<<b
        adj[b]|=1<<a
    def connected(m):
        seen=front=m&-m
        while front:
            new=0
            for i in bits(front):
                new|=adj[i]
            front=new&m&~seen
            seen|=front
        return seen==m
    full=(1<<d)-1
    # Bonds suffice: split disconnected sides into components, using zero
    # total divergence and the triangle inequality. Each bond is a primal cycle.
    B=np.array([[int(m>>i&1) for i in range(d)]
                for m in range(1,1<<(d-1)) if connected(m) and connected(full^m)],
               dtype=np.int16)
    cross=(B[:,u]!=B[:,v]).astype(np.int16)
    cap=cross@np.array([len(groups[e]) for e in es],dtype=np.int16)
    odd=cap%2==1
    assert min(cap[odd])==11
    short=(cap==11)
    live=cross[short].any(axis=0)
    # A minimal repair never uses two edges of the same parallel dual class.
    X=cross[:,live]
    ids=[i for i in range(len(es)) if live[i]]
    rows=[tuple(np.flatnonzero(row).tolist()) for row in X]
    N=len(ids)
    degmax=[len(p)+sum(i in es[j] for j in ids) for i,p in enumerate(fs)]
    options=[tuple(z for z in range(-h//11-1,h//11+1)
                   if abs(11*z)<=h and (z-len(p))%2==0)
             for h,p in zip(degmax,fs)]
    firstodd=next(i for i,p in enumerate(fs) if len(p)%2)
    options[firstodd]=tuple(x for x in options[firstodd] if x>0)
    demands=np.array([z for z in product(*options) if sum(z)==0],dtype=np.int16)
    lhs=11*np.abs(demands@B.T)
    req=np.maximum(0,(lhs-cap+1)//2)
    possible=(req<=X.sum(axis=1)).all(axis=1)
    req=np.unique(req[possible],axis=0)
    # F hits every 11-cycle. For each possible divergence vector, require F
    # to FAIL some cut inequality. UNSAT then covers all asymmetric F at once.
    with Solver(name='g3') as sol:
        for i in np.flatnonzero(short):
            sol.add_clause([j+1 for j in rows[i]])
        top=N
        thresholds={}
        def atleast(i,k):
            nonlocal top
            lits=tuple(j+1 for j in rows[i])
            key=(lits,k)
            if key not in thresholds:
                if len(lits)==1:
                    assert k==1
                    thresholds[key]=lits[0]
                else:
                    with ITotalizer(lits=list(lits),ubound=k-1,top_id=top) as t:
                        sol.append_formula(t.cnf.clauses)
                        thresholds[key]=t.rhs[k-1]
                        top=max(top,t.top_id)
            return thresholds[key]
        for r in req:
            sol.add_clause(list({-atleast(i,int(r[i])) for i in np.flatnonzero(r)}))
        sat=sol.solve()
        F=[]
        if sat:
            model=set(sol.get_model())
            F={j for j in range(N) if j+1 in model}
            for j in sorted(F):
                if all((F-{j}).intersection(rows[i]) for i in np.flatnonzero(short)):
                    F.remove(j)
            ix=sorted(F)
            increments=X[:,ix].sum(axis=1)
            assert all((cap+2*increments)[odd]>=13)
            assert not np.any((lhs<=cap+2*increments).all(axis=1))
            F=[min(groups[es[ids[j]]]) for j in ix]
    return (int(short.sum()),len(B),len(demands),len(req)),F

results=Counter()
for pair in combinations(range(8),2):
    counts,F=test(pair)
    results[bool(F)]+=1
    print(pair,"11-cycles/bonds/demands/distinct viable cut systems",counts,
          "minimal non-C11 repair "+str(F) if F else "ALL repairs C11-colorable",flush=True)
print("pairs all C11 / with non-C11 repairs:",results[False],results[True])
```
