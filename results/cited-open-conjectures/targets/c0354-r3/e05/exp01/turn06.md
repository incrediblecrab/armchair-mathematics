```python
from math import comb
from itertools import accumulate
from hashlib import sha256
from collections import Counter
import numpy as np

def bits(r):
    return int.from_bytes(np.packbits(r,bitorder="little").tobytes(),"little")

def mix(x):
    x &= 0xffffffff
    x = ((x^(x>>16))*0x7feb352d)&0xffffffff
    x = ((x^(x>>15))*0x846ca68b)&0xffffffff
    return x^(x>>16)

U = np.array([[0,*accumulate((w>>h)&1 for h in range(9))] for w in range(512)],
             dtype=np.int16)
K = np.maximum.reduce([U[:,h,None]+U[None,:,h]-h for h in range(10)])
types = [(a,d-a) for d in range(4) for a in range(d+1)]
V = [(a,w,b) for a,b in types for w in range(512)
     if K[w,w]>=max(2*a,2*(int(U[w,9])+b)-9)]
B = [(i,(1<<(2*i+t))-1,4-i) for i in range(5) for t in (0,1)]
A,W,E = np.array(V).T
Z = U[W,9]+E
D = K[W[:,None],W] < np.maximum(A[:,None]+A,Z[:,None]+Z-9)
rows = [np.ones(len(V),dtype=bool)] + [
    K[W,v]>=np.maximum(A+i,Z+int(U[v,9])+j-9) for i,v,j in B]
cat = np.array([types.index((a,b)) for a,w,b in V])
C = [[comb(p,a) for a in range(5)] for p in range(700)]
T = [[sum(comb(p+2*i,j) for j in range(i+1)) for i in range(5)] for p in range(700)]
counts = [np.bincount(cat[r],minlength=10).tolist() for r in rows]

jobs = [[] for _ in rows]
for p in range(2,700):
    for q in range(p,700):
        P = 2*max(T[p][i]*T[q][4-i] for i in range(5))
        bw = [C[p][i]*C[q][4-i] for i in range(5)]
        z = p+q
        if 512+260*z+92*comb(z,2)+20*comb(z,3)+max(bw)<=P: continue
        wt = [C[p][a]*C[q][b] for a,b in types]
        for k,r in enumerate(counts):
            pin = bw[(k-1)//2] if k else 0
            if (not k or pin) and pin+sum(x*y for x,y in zip(wt,r))>P:
                jobs[k].append((p,q,P,pin,wt))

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

def order(deg,seed):
    amp = (1,8,24,64,160,320,640,1024)[seed%8]
    return sorted(range(len(deg)),key=lambda i:(deg[i]+mix(i+0x9e3779b9*seed)%amp,i))

# Verify the generated conflict clique at each subtraction, not merely its cost.
def cover(ws,adj):
    r = ws.copy()
    active = sum(1<<i for i,x in enumerate(r) if x)
    total = 0
    while active:
        cand,cl,mask = active,[],0
        while cand:
            bit = cand&-cand
            v = bit.bit_length()-1
            cl.append(v)
            mask |= bit
            cand &= adj[v]
        t = min(r[v] for v in cl)
        for v in cl:
            assert (mask & ~adj[v]) == 1<<v
            r[v] -= t
            if not r[v]: active ^= 1<<v
        total += t
    assert not any(r)
    return total

records = []
special = None
for k in range(11):
    d,cats = quotient(k)
    deg = d.sum(axis=1).tolist()
    todo = [(p,q,P,pin,[sum(x*y for x,y in zip(c,wt)) for c in cats])
            for p,q,P,pin,wt in jobs[k]]
    for seed in (0,5,13,15):
        if not todo: break
        perm = order(deg,seed)
        adj = list(map(bits,d[np.ix_(perm,perm)]))
        rem = []
        for p,q,P,pin,ws in todo:
            c = cover([ws[i] for i in perm],adj)
            if c+pin<=P:
                records.append((p,q,k,seed,c+pin,P))
            else:
                rem.append((p,q,P,pin,ws))
        todo = rem
    for p,q,P,pin,ws in todo:
        assert (p,q,k)==(2,2,0)
        special = d,deg,ws,P

print("directly certified cases:",len(records),"seeds:",Counter(x[3] for x in records))
print("exceptions to order zero (p,q,k,seed,upper,P):",[r for r in records if r[3]])
print("SHA256 of sorted p,q,k,seed,upper,P CSV lines (LF including last):",
      sha256("".join(",".join(map(str,r))+"\n" for r in sorted(records)).encode()).hexdigest(),
      flush=True)

# Try to certify even the exact boundary-free optimum at (2,2) on the SAME
# quotient, with no graph folds. The central split loses two profiles of weight 1.
d,deg,ws,P = special
a,w,b = np.array(V).T
central = (U[w,4]>=a+2)&(U[w,9]-U[w,5]+b<=2)
sel = np.flatnonzero(central)
assert not D[np.ix_(sel,sel)].any()
lb = sum(comb(2,V[j][0])*comb(2,V[j][2]) for j in sel)
assert lb==966
print("(2,2) central split lower bound without boundary:",lb,"quotient vertices:",len(ws),flush=True)
best = (sum(ws),None)
for seed in range(512):
    perm = order(deg,seed)
    adj = list(map(bits,d[np.ix_(perm,perm)]))
    val = cover([ws[i] for i in perm],adj)
    best = min(best,(val,seed)) if best[1] is not None else (val,seed)
    if val==lb: break
print("best direct (upper,seed):",best,flush=True)
if best[0]>lb:
    # Split on a single quotient vertex. Excluding it or including it
    # exhausts all independent sets. Try high-weight, high-degree vertices.
    GG = list(map(bits,d))
    active = sum(1<<j for j,x in enumerate(ws) if x)
    pivots = sorted((j for j,x in enumerate(ws) if x),
                    key=lambda j:(-ws[j]*(GG[j]&active).bit_count(),j))[:24]
    found = False
    for seed in dict.fromkeys([best[1],0,5,13,15,116,1,2,3,4,6,7]):
        perm = order(deg,seed)
        adj = list(map(bits,d[np.ix_(perm,perm)]))
        for v in pivots:
            excl = cover([ws[i] if i!=v else 0 for i in perm],adj)
            if excl>lb: continue
            incl = ws[v]+cover([ws[i] if i!=v and not d[i,v] else 0 for i in perm],adj)
            if incl<=lb:
                print("exact branch certificate (vertex,weight,seed,excl,incl):",
                      (v,ws[v],seed,excl,incl))
                found = True
                break
        if found: break
    if not found: print("no extra exact-optimum certificate from these pivots")
```
