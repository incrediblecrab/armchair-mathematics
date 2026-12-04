```python
from math import comb
from functools import cache
from collections import Counter
from time import monotonic
import numpy as np

start = monotonic()
H = 14
@cache
def S(d,r):
    return sum(comb(d,j) for j in range(r+1))

# The 317 open pairs from the conditional slice calculation.
lastq = [28,32,35,38,40,34,30,29,30,26,23,24,24,19,19,19,19,19]
params = [(p,q) for p,r in enumerate(lastq,2) for q in range(p,r+1)]
assert len(params) == 317
sl = [(a,j-a) for j in range(7) for a in range(j+1)]
cap0 = ((16384,), (6476,), (3473,2046), (1471,880),
        (470,299,259), (106,79,63), (15,13,11,9))
caps = np.array([cap0[a+b][min(a,b)] for a,b in sl], dtype=np.int64)
W = np.array([[comb(p,a)*comb(q,b) for a,b in sl] for p,q in params], dtype=np.int64)
spl = [[S(p+2*i,i)*S(q+14-2*i,7-i) for i in range(8)] for p,q in params]
P = np.array(list(map(max,spl)),dtype=np.int64)
LB = np.array([max(z-comb(p,i)*comb(q,7-i) for i,z in enumerate(row))
               for (p,q),row in zip(params,spl)], dtype=np.int64)

U = np.array([[(u & ((1<<h)-1)).bit_count() for h in range(15)]
              for u in range(1<<14)], dtype=np.int16)
K = U[:,-1]
peak = (2*U-np.arange(15)).max(axis=1)
# For fixed u, the pair's prefix surplus can attain its maximum at an
# end of a run of ones (also at 0 if u starts with a zero).
piv = [[(h,h-int(U[u,h]),int(K[u]-U[u,h])) for h in range(15)
        if (h==0 or (u>>(h-1))&1) and (h==14 or not ((u>>h)&1))]
       for u in range(1<<14)]
raw = []
for g,(a,b) in enumerate(sl):
    raw.extend((g,int(u)) for u in np.flatnonzero((peak>=2*a)&(peak>=2*K+2*b-14)))
assert len(raw)==62596

def bits(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")

def oracle(vertices):
    us = np.array([u for g,u in vertices])
    aa,bb = np.array([sl[g] for g,u in vertices],dtype=np.int16).T
    V = U[us]
    pre, suf = [], []
    for h in range(15):
        l = V[:,h]-aa
        r = 14-h-V[:,-1]+V[:,h]-bb
        pre.append([bits(l>=z) for z in range(21)])
        suf.append([bits(r>=z) for z in range(21)])
    def compat(g,u):
        a,b = sl[g]
        left = right = 0
        for h,l,r in piv[u]:
            left |= pre[h][l+a]
            right |= suf[h][r+b]
        return left & right
    return compat

allcompat = oracle(raw)
for i in range(0,len(raw),613):
    g,u = raw[i]; a,b = sl[g]
    test = []
    m = (U+(U[u]-np.arange(15))).max(axis=1)
    for gg,v in raw:
        x,y = sl[gg]
        test.append(m[v]>=max(a+x,int(K[u]+K[v])+b+y-14))
    assert allcompat(g,u)==bits(test)

# Merge only within a slice, so each class weight is an integer multiplicity
# times a single binomial monomial. Key equality compares the entire row.
classes = []
at = 0
for g in range(len(sl)):
    groups = {}
    while at<len(raw) and raw[at][0]==g:
        _,u = raw[at]
        row = allcompat(g,u)
        assert (row>>at)&1
        if row in groups:
            groups[row][1] += 1
        else:
            groups[row] = [u,1]
        at += 1
    classes.extend((g,u,m,len(raw)-row.bit_count()) for row,(u,m) in groups.items())
    del groups
assert sum(m for _,_,m,_ in classes)==62596
N = np.array([sum(m for gg,u,m,d in classes if gg==g) for g in range(len(sl))],
             dtype=np.int64)
print("profiles/classes:",len(raw),len(classes),"setup seconds:",round(monotonic()-start,2),flush=True)

best = W@caps
F = 4096
assert (F+1)*int((W@N).max()) < 2**63

def cover(seed,mode):
    si = params.index(seed)
    w = W[si].tolist()
    valid = [v for v in classes if w[v[0]]]
    if mode==0:
        valid.sort(key=lambda t:(-t[2]*w[t[0]],t[3],t[0],t[1]))
    elif mode==1:
        valid.sort(key=lambda t:(t[3],-t[2]*w[t[0]],t[0],t[1]))
    else:
        valid.sort(key=lambda t:((1+t[3])*2048//(t[2]*w[t[0]]),t[3],t[0],t[1]))
    rows = oracle([(g,u) for g,u,_,_ in valid])
    n = len(valid); full = (1<<n)-1
    conflicts = [full ^ rows(g,u) for g,u,_,_ in valid]
    rem = [m*w[g] for g,u,m,d in valid]
    types = [1<<g for g,u,m,d in valid]
    mask = full
    cert = Counter()
    iterations = 0
    while mask:
        av = mask
        clique = []
        ts = 0
        while av:
            i = (av & -av).bit_length()-1
            clique.append(i)
            ts |= types[i]
            av &= conflicts[i]
        charge = min(rem[i] for i in clique)
        assert charge>0
        cert[ts] += charge
        for i in clique:
            rem[i] -= charge
            if rem[i]==0:
                mask ^= 1<<i
        iterations += 1
    assert not any(rem)
    # A class in slice g gets exactly its new weight when its previous
    # charges are scaled by W_new[g]/w[g]. A conflict clique can pay the
    # largest such ratio among its slices. Round each ratio UP, not down.
    scale = np.zeros_like(W)
    missing = np.zeros(len(P),dtype=np.int64)
    for g,v in enumerate(w):
        if v:
            scale[:,g] = (F*W[:,g]+v-1)//v
        else:
            missing += caps[g]*W[:,g]
    numer = np.zeros(len(P),dtype=np.int64)
    for ts,charge in cert.items():
        mm = np.zeros(len(P),dtype=np.int64)
        while ts:
            bb = ts & -ts
            np.maximum(mm,scale[:,bb.bit_length()-1],out=mm)
            ts ^= bb
        numer += charge*mm
    # The actual cardinality is integral, so floor the upper bound.
    ub = numer//F + missing
    direct = sum(cert.values())
    assert ub[si]==direct and np.all(ub>=LB)
    np.minimum(best,ub,out=best)
    print("seed/mode",seed,mode,"cliques/patterns",iterations,len(cert),
          "direct/P",direct,int(P[si]),"still open",int((best>P).sum()),
          "elapsed",round(monotonic()-start,1),flush=True)

seeds = [(6,6),(2,2),(2,8),(3,5),(5,12),(6,25),(12,16),(2,20),
         (3,3),(4,4),(2,4),(4,9),(3,13),(8,14),(6,6),(2,2),(2,8),(4,4)]
for j,seed in enumerate(seeds):
    if monotonic()-start>235:
        break
    cover(seed,int(j>=14))
    if not np.any(best>P):
        break
live = np.flatnonzero(best>P)
print("cover survivors:",len(live),"by p (sorted q):",
      {p:[params[i][1] for i in live if params[i][0]==p]
       for p in sorted({params[i][0] for i in live})})
print("small cases (p,q,split-minus-pin lower,P,upper):",
      [(p,q,int(LB[i]),int(P[i]),int(best[i])) for i,(p,q) in enumerate(params) if q<=8])
```
