```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="two_caps_", dir="."))
source = r'''
from collections import Counter, deque
from itertools import combinations
import random
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def edge(u,v):
    return (u,v) if u<v else (v,u)

def edges(F):
    return [edge(x,F[(i+1)%len(F)]) for i,x in enumerate(F)]

def base(seq):
    faces=[tuple(range(7)),tuple(reversed(range(7)))]
    n=7
    for f,y in seq:
        F=faces[f]
        assert sum(y in H for H in faces)==2
        i=F.index(y)
        u,v=F[i-1],F[(i+1)%7]
        z=n
        P=tuple(range(n+1,n+5))
        faces[f]=F[:i]+(z,)+F[i+1:]
        faces.extend([(u,y)+P+(z,), (v,z)+P[::-1]+(y,)])
        n+=5
    mult=Counter(e for F in faces for e in edges(F))
    assert set(mult.values())=={2}
    return n,faces,sorted(mult)

def randseq(d,seed):
    rng=random.Random(seed)
    seq=[(0,0)]
    while len(seq)<d-1:
        n,faces,_=base(seq)
        cnt=Counter(v for F in faces for v in F)
        opts=[(f,y) for f,F in enumerate(faces) for y in F if cnt[y]==2]
        seq.append(rng.choice(opts))
    return seq

def seven(n,es):
    adj=[[] for _ in range(n)]
    for u,v in es:
        adj[u].append(v); adj[v].append(u)
    out=[]
    def visit(P):
        if len(P)==7:
            if P[0] in adj[P[-1]] and P[1]<P[-1]:
                out.append(tuple(edges(P)))
            return
        for v in adj[P[-1]]:
            if v>P[0] and v not in P:
                visit(P+[v])
    for u in range(n):
        visit([u])
    return out

def repairs(seq,seed,limit=None):
    n,F,es=base(seq)
    cycles=seven(n,es)
    rng=random.Random(seed)
    ids=list(range(1,len(es)+1)); rng.shuffle(ids)
    ix=dict(zip(es,ids))
    # One or two marks per face; total d+1 implies exactly two double faces.
    clauses=[[ix[e] for e in C] for C in cycles]
    for H in F:
        for triple in combinations(edges(H),3):
            clauses.append([-ix[e] for e in triple])
    clauses+=CardEnc.equals(ids,len(seq)+2,top_id=len(es),
                            encoding=EncType.seqcounter).clauses
    with Solver(name='g3',bootstrap_with=clauses) as s:
        count=0
        while (limit is None or count<limit) and s.solve():
            m=set(s.get_model())
            R=tuple(e for e in es if ix[e] in m)
            yield R
            s.add_clause([-ix[e] for e in R])
            count+=1

def body(seq,R):
    n,F,es=base(seq)
    insert={}
    adj=[[] for _ in range(n+2*len(R))]
    def add(u,v):
        adj[u].append(v); adj[v].append(u)
    for u,v in es:
        if (u,v) in R:
            insert[u,v]=(n,n+1); insert[v,u]=(n+1,n)
            add(u,n); add(n,n+1); add(n+1,v); n+=2
        else:
            add(u,v)
    rims=[]
    for H in F:
        walk=[]
        for i,u in enumerate(H):
            v=H[(i+1)%7]
            walk.extend((u,)+insert.get((u,v),()))
        assert len(walk) in (9,11)
        if len(walk)==11:
            rims.append(tuple(walk))
    assert len(rims)==2
    return adj,*rims

def parity(adj):
    n=len(adj)
    D=np.full((2,n,n),9,dtype=np.int16)
    for u in range(n):
        D[0,u,u]=0
        Q=deque([(u,0,0)])
        while Q:
            v,b,j=Q.popleft()
            if j==8: continue
            for w in adj[v]:
                if D[1-b,u,w]>j+1:
                    D[1-b,u,w]=j+1; Q.append((w,1-b,j+1))
    assert np.all(D[1].diagonal()==9)
    return D

def words():
    a=[]
    def rec(P):
        if len(P)==11:
            if P[-1]+P[0] in (4,5): a.append(P)
        else:
            for p in (1,2,3,4):
                if not P or P[-1]+p in (4,5): rec(P+(p,))
    rec(())
    return np.array(a,dtype=np.int16)
WORDS=words()

def labels(D,rim):
    # A short odd cycle through one hub uses two distinct spokes.
    ok=np.ones(len(WORDS),dtype=bool)
    for i,j in combinations(range(11),2):
        u,v=rim[i],rim[j]
        e,o=D[:,u,v]
        a,b=2*WORDS[:,i],2*WORDS[:,j]
        ok &= (a+b+o>=9)&(18-a-b+o>=9)&(9+a-b+e>=9)&(9+b-a+e>=9)
    return WORDS[ok]

def partners(D,rim1,rim2,P,B):
    # First-cap hub-to-rim2 distances through each possible first spoke.
    e=D[0][np.ix_(rim1,rim2)]; o=D[1][np.ix_(rim1,rim2)]
    a=2*P[:,None]
    he=np.minimum(a+e,9-a+o).min(axis=0)
    ho=np.minimum(a+o,9-a+e).min(axis=0)
    # A short odd cycle using BOTH hubs splits into two opposite-parity
    # hub-to-hub walks. Conversely, concatenation detects an odd closed walk.
    b=2*B
    even=np.minimum(he+b,ho+9-b).min(axis=1)
    odd=np.minimum(ho+b,he+9-b).min(axis=1)
    return even+odd>=9

def instance(seq,R):
    adj,U,V=body(seq,R)
    D=parity(adj)
    A,B=labels(D,U),labels(D,V)
    K=np.array([partners(D,U,V,P,B) for P in A],dtype=bool)
    return adj,U,V,A,B,K
'''
(work/"caps.py").write_text(source)
import sys, pickle
sys.path.insert(0,str(work))
from caps import *

print("directory",str(work),"adjacency-eligible cyclic words",len(WORDS),flush=True)
cases=[]
for d in range(3,9):
    for trial in range(2):
        seq=randseq(d,173*d+trial)
        seed=191*d+trial
        it=repairs(seq,seed,None if d==3 else 12)
        rs=list(it)
        if not rs:
            print("NO REPAIR",d,seq,flush=True)
            continue
        rng=random.Random(seed)
        R=rng.choice(rs)
        adj,U,V,A,B,K=instance(seq,R)
        cases.append((seq,R))
        print("d",d,"trial",trial,"repairs",len(rs),
              "exhaustive" if d==3 else "sampled",
              "seven_cycles",len(seven(*base(seq)[::2])),
              "shared_rim_vertices",len(set(U)&set(V)),
              "labels",len(A),len(B),"joint_eligible",int(K.sum()),
              "joint_rejected",int(K.size-K.sum()),flush=True)
with (work/"cases.pkl").open("wb") as f: pickle.dump(cases,f)
```
