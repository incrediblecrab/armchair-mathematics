```python
from itertools import product
from math import comb, prod
from fractions import Fraction
from collections import Counter
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

start = monotonic()
rng = np.random.default_rng(30140202)
d = np.array([10,2,2,1,1,1,13], dtype=np.int16)
V, W, mask, common = [], [], [], 0
for v in product(*(range(int(h)+1) for h in d)):
    a,b,c,e,f,g,h = v
    k = sum(v)
    m = sum(1<<j for j,t in enumerate((a+b+c,a+c+e+f,a+b+e+g))
            if t >= 8 and k-t <= 7)
    if m:
        w = prod(comb(int(z),t) for z,t in zip(d,v))
        if m == 7:
            common += w
        else:
            V.append(v); W.append(w); mask.append(m)
idx = {v:i for i,v in enumerate(V)}
swap = np.array([idx[(a,c,b,e,g,f,h)] for a,b,c,e,f,g,h in V])
_, orb = np.unique(np.minimum(swap,np.arange(len(V))),return_inverse=True)
orb = orb.ravel()
V = np.array(V,dtype=np.int16)
W, mask = np.array(W,dtype=np.int64), np.array(mask)
G,D = len(V),int(orb.max())+1
K = V.sum(axis=1)
w = np.zeros(D,dtype=np.int64)
np.add.at(w,orb,W)
assert all(common+W[(mask&t)!=0].sum()==170532508 for t in (1,2,4))
A = np.zeros((G,G),dtype=bool)
for i in range(G):
    j = np.flatnonzero((mask[:i]&mask[i])==0)
    z = np.maximum(0,V[i]+V[j]-d).sum(axis=1)
    j = j[z <= np.maximum(1,K[i]+K[j]-29)]
    A[i,j] = A[j,i] = True
i,j = np.nonzero(np.triu(A,1))
E = np.unique(np.sort(np.column_stack((orb[i],orb[j])),axis=1),axis=0)
T = []
for i in np.flatnonzero(mask==1):
    b,c = np.flatnonzero(A[i]&(mask==2)), np.flatnonzero(A[i]&(mask==4))
    j,k = np.nonzero(A[np.ix_(b,c)])
    T.extend(zip(np.full(len(j),i),b[j],c[k]))
T = np.array(T,dtype=np.int16)

# For an odd cycle, in each cell, each coordinate must agree on at least
# one edge. An edge at its minimum intersection has |d-a-b| agreements.
# Each extra unit of intersection supplies two more agreements. This gives
# the deficit below; sufficiency is checked by explicit cyclic intervals.
def liftable(S):
    U = np.roll(S,-1,axis=1)
    z = V[S]+V[U]-d
    spare = np.maximum(1,K[S]+K[U]-29)-np.maximum(z,0).sum(axis=2)
    assert np.all(spare>=0)
    twice = np.maximum(0,d-np.abs(z).sum(axis=1))
    assert np.all(twice%2==0)
    return twice.sum(axis=1) <= 2*spare.sum(axis=1)

def witness(seq):
    seq = np.asarray(seq)
    v = V[seq].astype(int)
    L = len(v)
    u = np.roll(v,-1,axis=0)
    z = v+u-d
    cap = np.maximum(1,K[seq]+np.roll(K[seq],-1)-29)
    spare = cap-np.maximum(z,0).sum(axis=1)
    bits = [0]*L
    off = 0
    for c,h in enumerate(map(int,d)):
        need = max(0,(h-int(np.abs(z[:,c]).sum()))//2)
        pay = np.zeros(L,dtype=int)
        for e in range(L):
            pay[e] = min(need,spare[e]); need -= pay[e]; spare[e] -= pay[e]
        assert need == 0
        # Starting-position increments for circular intervals of given sizes.
        # At minimum intersection these range from min(a,h-b) to max(a,h-b).
        # Allowing pay[e] extra intersection extends each end by pay[e].
        lo = np.minimum(v[:,c],h-u[:,c])-pay
        hi = np.maximum(v[:,c],h-u[:,c])+pay
        left = (L//2)*h-int(lo.sum())
        assert 0 <= left <= int((hi-lo).sum())
        pos = 0
        for e in range(L):
            for j in range(v[e,c]):
                bits[e] |= 1<<(off+(pos+j)%h)
            extra = min(left,int(hi[e]-lo[e]))
            left -= extra
            pos += int(lo[e])+extra
        assert left==0 and pos%h==0
        cell = ((1<<h)-1)<<off
        assert [(x&cell).bit_count() for x in bits]==v[:,c].tolist()
        off += h
    overlaps = [(x&y).bit_count() for x,y in zip(bits,bits[1:]+bits[:1])]
    assert all(a<=b for a,b in zip(overlaps,cap))
    return bits,overlaps,cap.tolist()

assert not any(liftable(S).any() for S in np.array_split(T,20))
# Sample longer cycles tight at P,Q,R. Replace a singleton-mask vertex u
# by u,v,u' where v has complementary mask, and u' conflicts with v and
# the successor of u. Repetition of a profile is allowed: the witness
# verifies actual sets, and averaging counts occurrences with multiplicity.
ls = [np.flatnonzero(A[i] & (mask == 7-mask[i])) for i in range(G)]
deg = np.array(list(map(len,ls)))
tab = np.zeros((G,max(deg)),dtype=np.int16)
for i,l in enumerate(ls):
    tab[i,:len(l)] = l

pool = {}
tried, passed = Counter(), Counter()
for batch in range(32):
    count = 3000
    S = T[rng.integers(len(T),size=count)]
    S = S[np.arange(count)[:,None],np.argsort(rng.random((count,3)),axis=1)]
    for L in range(5,16,2):
        selectable = np.isin(mask[S],(1,2,4)) & (deg[S]>0)
        S = S[selectable.any(axis=1)]
        selectable = selectable[selectable.any(axis=1)]
        n = len(S)
        if not n:
            break
        pos = np.argmax(np.where(selectable,rng.random(S.shape),-1),axis=1)
        S = S[np.arange(n)[:,None],(pos[:,None]+np.arange(L-2))%(L-2)]
        a = S[:,0]
        b = tab[a,(rng.random(n)*deg[a]).astype(int)]
        a2 = a.copy()
        for attempt in range(3):
            alt = tab[b,(rng.random(n)*deg[b]).astype(int)]
            use = A[alt,S[:,1]] & (rng.random(n)<0.7)
            a2[use] = alt[use]
        S = np.column_stack((a,b,a2,S[:,1:]))
        good = liftable(S)
        tried[L] += len(S); passed[L] += int(good.sum())
        ids = np.flatnonzero(good)
        if len(ids):
            if L not in pool:
                pool[L] = []
                z = S[ids[0]]
                print("first verified length",L,"profiles",z.tolist(),
                      "30-bit sets in cell order, intersections, caps",witness(z),flush=True)
            pool[L].append(S[ids].copy())
print("tested / jointly liftable by length:",[(l,tried[l],passed[l]) for l in tried],flush=True)

seqs, folded = {}, {}
for L,parts in pool.items():
    s = np.concatenate(parts)
    f = np.sort(orb[s],axis=1)
    unique, ix = np.unique(f,axis=0,return_index=True)
    seqs[L],folded[L] = s[ix],unique.astype(np.int16)
del pool
print("distinct verified orbit rows:",{l:len(s) for l,s in seqs.items()},flush=True)

active = {l:np.zeros(len(s),dtype=bool) for l,s in seqs.items()}
best = Fraction(178810393)
for it in range(16):
    blocks = [(2,E)] + [(l,folded[l][a]) for l,a in active.items() if a.any()]
    rr,cc,rhs,off = [],[],[],0
    for l,f in blocks:
        rr.append(np.repeat(np.arange(off,off+len(f)),l))
        cc.append(f.ravel())
        rhs.append(np.full(len(f),l//2))
        off += len(f)
    rr,cc,rhs = np.concatenate(rr),np.concatenate(cc),np.concatenate(rhs)
    B = coo_matrix((np.ones(len(rr)),(rr,cc)),shape=(off,D)).tocsr()
    left = 282-(monotonic()-start)
    if left < 3:
        break
    r = linprog(-w,A_ub=B,b_ub=rhs,bounds=(0,1),method="highs",
                options={"time_limit":min(45.,left)})
    if not r.success:
        print(r.message,flush=True)
        break
    den = 10**7
    y = np.maximum(0,np.rint(-r.ineqlin.marginals*den)).astype(np.int64)
    cover = np.zeros(D,dtype=np.int64)
    np.add.at(cover,cc,y[rr])
    ub = common+Fraction(int(y@rhs)+int(np.maximum(0,den*w-cover).sum()),den)
    off = len(E)
    dual = {}
    for l,a in active.items():
        ids = np.flatnonzero(a)
        used = ids[y[off:off+len(ids)]>0]
        for j in used:
            witness(seqs[l][j])
        dual[l] = len(used)
        off += len(ids)
    assert off==len(y) and ub>=170532508
    best = min(best,ub)
    print("round",it,"exact partial-profile upper bound",ub,"cycle support",dual,flush=True)
    if ub < 170532509:
        break
    added = 0
    for l,f in folded.items():
        violation = r.x[f].sum(axis=1)-l//2
        ids = np.flatnonzero((violation>1e-7)&~active[l])
        if len(ids)>650:
            score = violation[ids]+rng.uniform(0,1e-6,len(ids))
            ids = ids[np.argpartition(score,-650)[-650:]]
        active[l][ids] = True
        added += len(ids)
    if not added:
        break
print("certified integer bracket, arbitrary selections in P union Q union R:",
      170532508,best.numerator//best.denominator,flush=True)
```
