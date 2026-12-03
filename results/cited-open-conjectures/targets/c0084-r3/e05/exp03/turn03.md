```python
from itertools import permutations, product, combinations
from collections import Counter
import numpy as np

# On the same 36 complete ideals, distinguish "the three cuts never
# compete" from "they compete but produce no defect above a zero".
cuts = (0, 2, 4)
pairs = list(combinations(range(6), 2))
tops = sorted({
    (a[0]+6, b[0], a[1], b[1]-6, a[2]+6, b[2]-6)
    for A,B in [((1,3,5),(2,4,6)), ((2,4,6),(1,3,5))]
    for a in permutations(A) for b in permutations(B) if b[0]<a[1]
})
U = np.array([u for s in product((-1,0,1), repeat=6) if sum(s)==0
              for u in permutations(tuple(i+1+6*k for i,k in enumerate(s)))],
             dtype=np.int16)
weights = 18**np.arange(5,-1,-1,dtype=np.int64)
def key(x):
    return (np.asarray(x)+5) @ weights
U = U[np.argsort(key(U))]
K = key(U)
ti = np.searchsorted(K,key(tops))
assert np.array_equal(U[ti],tops)

# For shifts |h| <= 3 the six prefix ray caps lie in [-29,30].
# Below -29 every rank is i-j+1, above 30 every rank is zero.
js = np.arange(-29,31)
ray = np.maximum(0,(np.arange(-29,31)[:,None]-js)//6+1).astype(np.int8)
def ranks(X,i):
    return sum(ray[X[:,p]+(29 if p<i else 23)] for p in range(6))
def maximal(X):
    return (X[...,0]>X[...,1]) & (X[...,2]>X[...,3]) & (X[...,4]>X[...,5])

M = np.ones((len(tops),len(U)),dtype=bool)
wr = []
for i in cuts:
    R = ranks(U,i)
    wr.append(R[ti].copy())
    for a in range(len(tops)):
        M[a] &= (R <= wr[-1][a]).all(axis=1)
keep = M.any(axis=0)
U,K,M = U[keep],K[keep],M[:,keep]
N = len(U)
ell = np.r_[sum(abs((U[:,q]-U[:,p])//6) for p,q in pairs),-100]
mx = np.r_[maximal(U),False]

# Within an ideal both windows have entries in [-5,12], so |h| <= 2.
labels = [(p,q,h) for p,q in pairs for h in range(-2,3)]
adj = np.full((N,len(labels)),N,dtype=np.int32)
for c,(p,q,h) in enumerate(labels):
    b,d = U[:,q]+6*h,U[:,p]-6*h
    src = np.flatnonzero((b>=-5)&(b<=12)&(d>=-5)&(d<=12))
    target = K[src]+(b[src]-U[src,p])*weights[p]+(d[src]-U[src,q])*weights[q]
    dest = np.searchsorted(K,target)
    ok = (dest<N)&(K[np.minimum(dest,N-1)]==target)
    adj[src[ok],c] = dest[ok]

# If even one cut admits a window, its largest prefix cap is at most
# max(w) <= 12, hence every window entry <= 18. For |h|>=4 at least
# one new entry is >= -5+24=19. Thus |h|<=3 exhausts exclusive rejections.
lbl = [(p,q,h) for p,q in pairs for h in range(-3,4)]
pp,qq,hh = np.array(lbl,dtype=np.int16).T
ix = np.arange(len(lbl))
hist = np.zeros(8,dtype=np.int64)
hist_max = hist.copy()
jump = Counter()
bestscore = None
best = None
for a,w in enumerate(tops):
    L = int(ell[np.searchsorted(K,key(w))])
    inside = np.r_[M[a],False]
    ids = np.flatnonzero(inside)
    Q = np.full(N+1,-1,dtype=np.int16)
    Q[ids] = inside[adj[ids]].sum(axis=1)-L
    peak = Q.copy()
    for k in range(L-1,-1,-1):
        src = ids[ell[ids]==k]
        e = adj[src]
        peak[src] = np.maximum(Q[src],np.where(ell[e]==k+1,peak[e],-1).max(axis=1))
    xid = ids[mx[ids]]
    rises = xid[peak[xid]>Q[xid]]
    jump.update(zip(map(int,Q[rises]),map(int,peak[rises])))
    zero = xid[Q[xid]==0]
    assert not np.any(peak[zero])
    for start in range(0,len(zero),96):
        src = zero[start:start+96]
        X = U[src]
        Y = np.broadcast_to(X[:,None,:],(len(X),len(ix),6)).copy()
        Y[:,ix,pp] = X[:,qq]+6*hh
        Y[:,ix,qq] = X[:,pp]-6*hh
        flat = Y.reshape(-1,6)
        bits = np.zeros(Y.shape[:2],dtype=np.uint8)
        for k,i in enumerate(cuts):
            passes = (ranks(flat,i)<=wr[k][a]).all(axis=1)
            bits |= passes.reshape(bits.shape).astype(np.uint8)<<k
        assert np.all((bits==7).sum(axis=1)==L)
        ym = maximal(Y)
        sig = np.zeros(len(X),dtype=np.uint8)
        sigmax = sig.copy()
        for k in range(3):
            exclusive = bits==(7^(1<<k))
            sig |= exclusive.any(axis=1).astype(np.uint8)<<k
            sigmax |= (exclusive&ym).any(axis=1).astype(np.uint8)<<k
        hist += np.bincount(sig,minlength=8)
        hist_max += np.bincount(sigmax,minlength=8)
        for j,x in enumerate(src):
            r = L-int(ell[x])
            score = (int(sigmax[j]).bit_count(),int(sig[j]).bit_count(),r,-L)
            if bestscore is None or score>bestscore:
                bestscore = score
                def window(v):
                    return tuple(map(int,v))
                exclusive_examples = {}
                for k,i in enumerate(cuts):
                    ex = bits[j]==(7^(1<<k))
                    if ex.any():
                        c = next(iter(np.flatnonzero(ex&ym[j])),np.flatnonzero(ex)[0])
                        p,q,h = lbl[c]
                        exclusive_examples[i] = (p+1,q+1+6*h,window(Y[j,c]),bool(ym[j,c]))
                e = adj[x]
                good = e[inside[e]&mx[e]&(ell[e]>ell[x])]
                best = dict(w=w,x=window(X[j]),length_w=L,length_x=int(ell[x]),
                            degree_x=L,max_defect_above=int(peak[x]),
                            exclusive_by_cut=exclusive_examples,
                            literal_max_up=sorted((window(U[v]),int(L+Q[v])) for v in good))
assert hist.sum()==hist_max.sum()==16328
print("Mask bit order is cuts 0,2,4. A set bit means some image fails only that cut.")
print("Zero maximal bottoms by mask, allowing any reflection image:",hist.tolist())
print("Zero maximal bottoms by mask, requiring the rejected image itself maximal:",hist_max.tolist())
print("Maximal bottoms with a strict defect rise above, by (bottom defect, peak):",sorted(jump.items()))
print("Strongest independent-cut control:",best)
```
