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
d = np.array([10,2,2,1,1,1,13], dtype=np.int16)
M = 170532508
V, W, masks, common = [], [], [], 0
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
            V.append(v); W.append(w); masks.append(m)
idx = {v:i for i,v in enumerate(V)}
sg = np.array([idx[(a,c,b,e,g,f,h)] for a,b,c,e,f,g,h in V])
_, orb = np.unique(np.minimum(sg,np.arange(len(V))),return_inverse=True)
orb = orb.ravel().astype(np.int32)
V = np.array(V,dtype=np.int16)
W, masks = np.array(W,dtype=np.int64), np.array(masks)
N, D = len(V),int(orb.max())+1
K = V.sum(axis=1,dtype=np.int16)
w = np.zeros(D,dtype=np.int64)
np.add.at(w,orb,W)
assert all(common+W[(masks&m)!=0].sum()==M for m in (1,2,4))

def edge(u,v):
    z = V[u]+V[v]-d
    return np.abs(z), np.maximum(1,K[u]+K[v]-29)-np.maximum(z,0).sum(axis=-1,dtype=np.int16)

A = np.zeros((N,N),dtype=bool)
for u in range(N):
    v = np.flatnonzero((masks[:u]&masks[u])==0)
    v = v[edge(u,v)[1]>=0]
    A[u,v] = A[v,u] = True
i,j = np.nonzero(np.triu(A,1))
E = np.unique(np.sort(np.column_stack((orb[i],orb[j])),axis=1),axis=0)
T = []
for i in np.flatnonzero(masks==1):
    b,c = np.flatnonzero(A[i]&(masks==2)), np.flatnonzero(A[i]&(masks==4))
    j,k = np.nonzero(A[np.ix_(b,c)])
    for u,v in zip(b[j],c[k]):
        if (i,u,v) <= (sg[i],sg[v],sg[u]):
            T.append((i,u,v))
T = np.array(T,dtype=np.int16)
F = orb[T]
missing = np.broadcast_to(d,(len(T),len(d))).copy()
capacity = np.zeros(len(T),dtype=np.int16)
for j in range(3):
    ad,s = edge(T[:,j],T[:,(j+1)%3])
    missing -= ad
    capacity += 2*s
missing = np.maximum(0,missing)
assert np.all(missing.sum(axis=1)>capacity)

# Augment a nonliftable profile triangle by traversing one complementary
# edge u--v out and back t times. Different occurrences of u can now be
# different actual sets. Price every such walk, not just random samples.
# The resulting row is x_i+x_j+x_k + t*(x_u+x_v) <= 1+t.
parts = []
for p in range(3):
    for u in np.flatnonzero(masks==(1<<p)):
        b = np.flatnonzero(T[:,p]==u)
        v = np.flatnonzero(A[u] & (masks==(7^int(masks[u]))))
        if not len(b) or not len(v):
            continue
        ad,s = edge(u,v)
        tmin = np.zeros((len(b),len(v)),dtype=np.int8)
        for t in range(1,9):
            rem = np.maximum(0,missing[b,None,:]-2*t*ad[None,:,:]).sum(axis=2,dtype=np.int16)
            ok = rem <= capacity[b,None]+4*t*s[None,:]
            tmin[(tmin==0)&ok] = t
        # If t=8 fails, extra repetitions cannot help: positive entries
        # of ad already cover the corresponding cell, and s must be zero.
        bi,vi = np.nonzero(tmin)
        if len(bi):
            parts.append(np.column_stack((b[bi],np.full(len(bi),u),v[vi],tmin[bi,vi])).astype(np.int32))
C = np.concatenate(parts)
del parts
tid,u,v,t = C.T
ou,ov = orb[u],orb[v]
print("triangle orbits, liftable triangle/edge choices, least repetitions:",
      len(T),len(t),dict(sorted(Counter(t.tolist()).items())),flush=True)

def witness(row):
    ti,u,v,t = map(int,C[row])
    seq = T[ti].tolist()
    j = seq.index(u)
    seq = (seq[j:]+seq[:j])[:1]+[v,u]*t+(seq[j:]+seq[:j])[1:]
    z = V[seq].astype(int)
    nz = np.roll(z,-1,axis=0)
    rank = z.sum(axis=1)
    cap = np.maximum(1,rank+np.roll(rank,-1)-29)
    delta = z+nz-d
    spare = cap-np.maximum(0,delta).sum(axis=1)
    bits = [0]*len(seq)
    off = 0
    for c,h in enumerate(map(int,d)):
        need = max(0,h-int(np.abs(delta[:,c]).sum()))//2
        pay = np.minimum(spare,np.maximum(0,need-np.r_[0,np.cumsum(spare)[:-1]]))
        assert pay.sum()==need
        spare -= pay
        lo = np.minimum(z[:,c],h-nz[:,c])-pay
        hi = np.maximum(z[:,c],h-nz[:,c])+pay
        left = (len(seq)//2)*h-int(lo.sum())
        assert 0<=left<=int((hi-lo).sum())
        pos = 0
        for j in range(len(seq)):
            for a in range(int(z[j,c])):
                bits[j] |= 1<<(off+(pos+a)%h)
            extra = min(left,int(hi[j]-lo[j]))
            pos += int(lo[j])+extra
            left -= extra
        assert left==0 and pos%h==0
        cell = ((1<<h)-1)<<off
        assert [(a&cell).bit_count() for a in bits]==z[:,c].tolist()
        off += h
    assert all((a&b).bit_count()<=k for a,b,k in zip(bits,bits[1:]+bits[:1],cap))

rng = np.random.default_rng(5152026)
chosen = np.zeros(len(t),dtype=bool)
best = Fraction(43336482964507,250000)
for it in range(65):
    ids = np.flatnonzero(chosen)
    ne,nc = len(E),len(ids)
    rr = np.r_[np.repeat(np.arange(ne),2),ne+np.repeat(np.arange(nc),5)]
    cc = np.r_[E.ravel(),np.column_stack((F[tid[ids]],ou[ids],ov[ids])).ravel()]
    val = np.r_[np.ones(2*ne,dtype=np.int16),
                np.column_stack((np.ones((nc,3),dtype=np.int16),t[ids],t[ids])).ravel()]
    rhs = np.r_[np.ones(ne,dtype=np.int16),1+t[ids]]
    B = coo_matrix((val,(rr,cc)),shape=(ne+nc,D)).tocsr()
    left = 279-(monotonic()-start)
    if left < 3:
        break
    r = linprog(-w,A_ub=B,b_ub=rhs,bounds=(0,1),method="highs",
                options={"time_limit":min(55.,left)})
    if not r.success:
        print("LP stopped:",r.message,flush=True)
        break
    den = 10**7
    y = np.maximum(0,np.rint(-r.ineqlin.marginals*den)).astype(np.int64)
    cover = np.zeros(D,dtype=np.int64)
    np.add.at(cover,cc,val*y[rr])
    ub = common+Fraction(int(y@rhs)+int(np.maximum(0,den*w-cover).sum()),den)
    assert ub>=M
    if it==0 or ub<best or it%5==0:
        used = ids[y[ne:]>0]
        for c in used:
            witness(c)
        print("round",it,"active",nc,"exact UB",ub,"positive verified walks by length",
              dict(sorted(Counter((3+2*t[used]).tolist()).items())),
              "seconds",round(monotonic()-start,1),flush=True)
        best = min(best,ub)
    if ub < M+1:
        break
    head = r.x[F].sum(axis=1)-1
    gap = head[tid]-t*(1-r.x[ou]-r.x[ov])
    cand = np.flatnonzero((gap>1e-7)&~chosen)
    if not len(cand):
        print("exhausted all single-edge extensions",flush=True)
        break
    # Retain maximally violated extensions across different triangles.
    score = gap[cand]+rng.uniform(0,1e-8,len(cand))
    peak = np.full(len(T),-np.inf)
    np.maximum.at(peak,tid[cand],score)
    picks = cand[score==peak[tid[cand]]]
    if len(picks)>1800:
        score = gap[picks]+rng.uniform(0,1e-6,len(picks))
        picks = picks[np.argpartition(score,-1800)[-1800:]]
    chosen[picks] = True
print("certified integer bracket for arbitrary selections:",M,best.numerator//best.denominator,flush=True)
```
