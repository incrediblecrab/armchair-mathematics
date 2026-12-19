```python
from fractions import Fraction
from itertools import chain
from collections import Counter
import time
import numpy as np
import networkx as nx
from scipy.optimize import linprog

# Test an all-k strengthening of the SAME minimum-cost search. Normalize the
# stretches by k-1 and keep only pentagon constraints, obtaining a fractional
# cost lower bound gamma(p). If gamma(p) >= p(V)-2*A then for every k >= 2
# the strict-test margin is at most p(V)-3*A, already negative on these seeds.
def seed(n):
    G = nx.cycle_graph(5)
    for v in (0,2,6,9,12,15)[:(n-5)//3]:
        x,y = sorted(G[v])
        z = len(G)
        G.add_edges_from([(x,z),(y,z),(v,z+1),(z+1,z+2),(z+2,z)])
    return G

def close_up(a,n):
    for i in range(n):
        h = 1<<i
        b = a.reshape(-1,2*h)
        np.maximum(b[:,h:],b[:,:h],out=b[:,h:])

def run(n,secs):
    start = time.monotonic()
    G = seed(n)
    E = sorted(tuple(sorted(e)) for e in G.edges)
    em = [2**u + 2**v for u,v in E]
    idx = {e:i for i,e in enumerate(E)}
    pent = []
    def walk(P):
        if len(P)==5:
            if P[-1] in G[P[0]] and P[1]<P[-1]:
                pent.append([idx[tuple(sorted(e))] for e in zip(P,P[1:]+P[:1])])
            return
        for u in G[P[-1]]:
            if u>P[0] and u not in P:
                walk(P+[u])
    for u in G:
        walk([u])
    M = np.zeros((len(pent),len(E)),dtype=int)
    for j,C in enumerate(pent):
        M[j,C]=1

    N = 1<<n
    pop = np.zeros(N,dtype=np.uint8)
    for i in range(n):
        h = 1<<i
        pop[h:2*h] = 1+pop[:h]
    A = np.zeros(N,dtype=np.uint8)
    for I in nx.find_cliques(nx.complement(G)):
        A[sum(1<<u for u in I)] = len(I)
    for i in range(n):
        h = 1<<i
        b = A.reshape(-1,2*h)
        np.maximum(b[:,:h],b[:,h:],out=b[:,:h])
    np.add(A,pop,out=A,where=A!=0)
    close_up(A,n)
    gap0 = (n+pop.astype(np.int16))-3*A.astype(np.int16)
    slope = (n+pop.astype(np.int16))-2*A.astype(np.int16)
    print("n,pentagons,max k=1 margin:",n,len(pent),int(gap0.max()),flush=True)
    assert gap0.max()==-1
    # Lower table stores ceilings on integer slopes proved admissible by
    # exact rational dual witnesses (i.e. floors of packing values).
    masks = [(sum(1<<i for i in C),sum(1<<v for v in set(chain.from_iterable(E[i] for i in C))))
             for C in pent]
    lb = np.zeros(N,dtype=np.uint8)
    def pack(i,U,S,c):
        if c>lb[U]:
            lb[U]=c
        for j in range(i,len(masks)):
            F,V = masks[j]
            if not S&F:
                pack(j+1,U|V,S|F,c+1)
    pack(0,0,0,0)
    close_up(lb,n)
    # Exact base packing: half a unit on each facial pentagon.
    ok,embedding = nx.check_planarity(G)
    assert ok
    seen = set()
    faceids = []
    for u,v in embedding.edges():
        if (u,v) not in seen:
            P = embedding.traverse_face(u,v,seen)
            assert len(P)==5
            ids = sorted(idx[tuple(sorted(e))] for e in zip(P,P[1:]+P[:1]))
            faceids.append(next(j for j,C in enumerate(pent) if sorted(C)==ids))
    assert np.all(M[faceids].sum(axis=0)==2) and len(faceids)%2==0
    lb += len(faceids)//2
    print("initially unresolved",int((slope>lb).sum()),flush=True)
    unresolved = []
    calls = 0
    batch = []
    while time.monotonic()-start < secs:
        live = slope>lb
        if unresolved:
            live[unresolved]=False
        if not live.any():
            break
        # A packing proven at a small mask is reusable at all its supersets.
        ix = np.flatnonzero(live)
        ix = ix[np.argsort(pop[ix],kind='stable')]
        count = 0
        for a in ix:
            a = int(a)
            if any((u&a)==u and val>=slope[a] for u,val in batch):
                continue
            c = np.array([1+int(a&e==e) for e in em])
            R = linprog(-np.ones(len(pent)),A_ub=M.T,b_ub=c,bounds=(0,None),method="highs")
            assert R.success
            y = [Fraction(float(t)).limit_denominator(10000) for t in R.x]
            load = [sum(y[j] for j in np.flatnonzero(col)) for col in M.T]
            assert min(y)>=0 and all(t<=v for t,v in zip(load,c))
            value = sum(y)
            need = int(slope[a])
            if value < need:
                x = [Fraction(float(-t)).limit_denominator(10000) for t in R.ineqlin.marginals]
                assert min(x)>=0 and all(sum(x[i] for i in C)>=1 for C in pent)
                assert sum(int(z)*t for z,t in zip(c,x))==value
                unresolved.append(a)
                if len(unresolved)<=3:
                    print("pentagon relaxation genuinely short: heavy,A,p-2A,gamma,x",
                          [v for v in G if a>>v&1],int(A[a]),need,value,
                          [(E[i],str(t)) for i,t in enumerate(x) if t],flush=True)
            H = 0
            for e,t in zip(em,load):
                if t>1:
                    H |= e
            val = int(value)
            if val>lb[H]:
                lb[H]=val
                batch.append((H,val))
            calls += 1
            count += 1
            if count>=120 or time.monotonic()-start>=secs:
                break
        if batch:
            close_up(lb,n)
            batch.clear()
    print("n,exact LP pairs checked,remaining unclassified,certified slope failures:",
          n,calls,int((slope>lb).sum())-len(unresolved),len(unresolved),flush=True)

for n,secs in [(17,45),(20,75),(23,145)]:
    run(n,secs)
```
