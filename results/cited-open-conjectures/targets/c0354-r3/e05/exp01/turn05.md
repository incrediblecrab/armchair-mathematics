```python
from math import comb
from itertools import accumulate
from collections import Counter
import numpy as np

# Seek a compact, reproducible certificate for all 1,956 finite decisions:
# try the same deterministic weighted conflict-clique cover on every instance.
H = 9
U = np.array([[0,*accumulate((w>>h)&1 for h in range(H))]
              for w in range(1<<H)], dtype=np.int16)
K = np.maximum.reduce([U[:,h,None]+U[None,:,h]-h for h in range(H+1)])
V = [(a,w,d-a) for d in range(4) for a in range(d+1) for w in range(512)
     if K[w,w]>=max(2*a,2*(int(U[w,9])+d-a)-9)]
B = [(i,(1<<(2*i+t))-1,4-i) for i in range(5) for t in (0,1)]
A,W,E = np.array(V).T
Z = U[W,9]+E
D = K[W[:,None],W] < np.maximum(A[:,None]+A,Z[:,None]+Z-9)
rows = [np.ones(len(V),dtype=bool)] + [
    K[W,v]>=np.maximum(A+i,Z+int(U[v,9])+j-9) for i,v,j in B]
typ = [(a,d-a) for d in range(4) for a in range(d+1)]
cat = np.array([typ.index((a,b)) for a,w,b in V])
C = [[comb(p,a) for a in range(5)] for p in range(700)]
T = [[sum(comb(p+2*i,j) for j in range(i+1)) for i in range(5)]
     for p in range(700)]
counts = [np.bincount(cat[r],minlength=10).tolist() for r in rows]
jobs = []
for p in range(1,700):
    for q in range(p,700):
        P = 2*max(T[p][i]*T[q][4-i] for i in range(5))
        bw = [C[p][i]*C[q][4-i] for i in range(5)]
        z = p+q
        if 512+260*z+92*comb(z,2)+20*comb(z,3)+max(bw)<=P: continue
        wt = [C[p][a]*C[q][b] for a,b in typ]
        for k,r in enumerate(counts):
            pin = bw[(k-1)//2] if k else 0
            if (not k or pin) and pin+sum(x*y for x,y in zip(wt,r))>P:
                jobs.append((p,q,k,P-pin,wt))
assert len(jobs)==1956
def bits(r):
    return int.from_bytes(np.packbits(r,bitorder="little").tobytes(),"little")
def mix(x):
    x &= 0xffffffff
    x = ((x^(x>>16))*0x7feb352d)&0xffffffff
    x = ((x^(x>>15))*0x846ca68b)&0xffffffff
    return x^(x>>16)

# One fixed representative per class of identical conflict neighborhoods.
# Members of a class are mutually compatible and have identical conflicts
# with all other classes. Their demands can be added, even if some are zero.
def quotient(k):
    ix = np.flatnonzero(rows[k])
    local = D[np.ix_(ix,ix)]
    group = {}
    for j,key in enumerate(map(bits,local)):
        group.setdefault(key,[]).append(j)
    groups = list(group.values())
    heads = np.array([g[0] for g in groups])
    d = local[np.ix_(heads,heads)]
    cats = [np.bincount(cat[ix[g]],minlength=10).tolist() for g in groups]
    return d,cats
def cover(ws,adj):
    r = ws.copy()
    active = sum(1<<i for i,x in enumerate(r) if x)
    total = 0
    while active:
        cand,cl = active,[]
        while cand:
            v = (cand&-cand).bit_length()-1
            cl.append(v)
            cand &= adj[v]
        t = min(r[v] for v in cl)
        for v in cl:
            r[v] -= t
            if not r[v]: active ^= 1<<v
        total += t
    return total

hard = []
wins = Counter()
for k in range(11):
    d,cats = quotient(k)
    deg = d.sum(axis=1).tolist()
    todo = [(p,q,lim,[sum(x*y for x,y in zip(c,wt)) for c in cats])
            for p,q,kk,lim,wt in jobs if kk==k and p>=2]
    for seed in range(32):
        if not todo: break
        amp = (1,8,24,64,160,320,640,1024)[seed%8]
        perm = sorted(range(len(deg)),key=lambda i:
                      (deg[i]+mix(i+0x9e3779b9*seed)%amp,i))
        adj = list(map(bits,d[np.ix_(perm,perm)]))
        rem = []
        for p,q,lim,ws in todo:
            c = cover([ws[i] for i in perm],adj)
            if c<=lim: wins[seed] += 1
            else: rem.append((p,q,lim,ws))
        todo = rem
    hard.extend((p,q,k) for p,q,lim,ws in todo)
print("p=1 jobs covered by (1.1):",sum(p==1 for p,q,k,lim,wt in jobs))
print("first successful order counts:",sorted(wins.items()))
print("need another certificate:",hard)
```
