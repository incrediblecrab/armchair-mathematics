```python
from itertools import permutations, product, combinations
from collections import Counter
import numpy as np

P = list(combinations(range(6), 2))
tops = sorted({
    (a[0]+6, b[0], a[1], b[1]-6, a[2]+6, b[2]-6)
    for A, B in [((1,3,5),(2,4,6)), ((2,4,6),(1,3,5))]
    for a in permutations(A) for b in permutations(B) if b[0] < a[1]
})

# Extend to the complete ideals of precisely the same tops.
# A downward right affine transposition either swaps two entries outright
# or moves both entries inside their old range. Thus [-5,12] suffices.
U = np.array([u for shifts in product((-1,0,1), repeat=6) if sum(shifts)==0
              for u in permutations(tuple(i+1+6*h for i,h in enumerate(shifts)))],
             dtype=np.int32)
weights = 18 ** np.arange(5, -1, -1, dtype=np.int64)
def keys(A):
    return (np.asarray(A)+5) @ weights
order = np.argsort(keys(U))
U = U[order]
K = keys(U)
wi = np.searchsorted(K, keys(tops))
assert np.array_equal(U[wi], tops)
M = np.ones((len(tops),len(U)), dtype=bool)
for i in (0,2,4):
    cap = U - 6*(np.arange(1,7)>i)
    # Above this threshold range all ranks vanish; below it every ray
    # contributes, and the rank is i-j+1 for every charge-zero window.
    R = np.stack([np.maximum(0,(cap-j)//6+1).sum(axis=1)
                  for j in range(-11,13)],axis=1).astype(np.int16)
    for a,t in enumerate(wi):
        M[a] &= np.all(R <= R[t],axis=1)
keep = M.any(axis=0)
U, K, M = U[keep], K[keep], M[:,keep]
N = len(U)
ell = np.r_[sum(abs((U[:,q]-U[:,p])//6) for p,q in P), -100]
maxJ = np.r_[(U[:,0]>U[:,1]) & (U[:,2]>U[:,3]) & (U[:,4]>U[:,5]), False]

# All reflections whose images can belong to the union, with N as sentinel.
# Right labels enumerate exactly the same literal images as left labels.
labels = [(p,q,h) for p,q in P for h in range(-2,3)]
adj = np.full((N,len(labels)), N, dtype=np.int32)
for c,(p,q,h) in enumerate(labels):
    b,d = U[:,q]+6*h,U[:,p]-6*h
    src = np.flatnonzero((b>=-5)&(b<=12)&(d>=-5)&(d<=12))
    target = K[src]+(b[src]-U[src,p])*(weights[p]-weights[q])
    dest = np.searchsorted(K,target)
    ok = (dest<N) & (K[np.minimum(dest,N-1)]==target)
    adj[src[ok],c] = dest[ok]

rows = Counter()
det, lost, coverdet = Counter(), Counter(), Counter()
samples = []
best = None
bestscore = None
active = 0
for a,w in enumerate(tops):
    top = int(np.searchsorted(K, keys(w)))
    L = int(ell[top])
    member = np.r_[M[a],False]
    ids = np.flatnonzero(member)
    edges = adj[ids]
    downward = member[edges] & (ell[edges] < ell[ids,None])
    assert np.array_equal(downward.sum(axis=1), ell[ids])
    Q = np.full(N+1,-1,dtype=np.int16)
    Q[ids] = member[edges].sum(axis=1) - L
    assert min(Q[ids])==0 and Q[top]==0
    above = np.full(N+1,N,dtype=np.int32)
    pos = ids[Q[ids]>0]
    above[pos] = pos
    for k in range(L-1,-1,-1):
        src = ids[(ell[ids]==k)&(Q[ids]==0)]
        if len(src):
            e = adj[src]
            above[src] = np.where(ell[e]==k+1, above[e], N).min(axis=1)
    mx = ids[maxJ[ids]]
    zero = mx[Q[mx]==0]
    test = zero[above[zero]!=N]
    active += bool(len(test))
    for name,subset in [('all',ids),('max',mx),('zero',zero),('test',test)]:
        for r,v in zip(*np.unique(L-ell[subset],return_counts=True)):
            rows[int(r),name] += int(v)
    for x in test:
        e = adj[x]
        up = e[(Q[e]>=0)&(ell[e]>ell[x])]
        good = up[maxJ[up]]
        n = int((Q[good]>0).sum())
        l = int(((Q[up]>0)&~maxJ[up]).sum())
        c = int(((Q[good]>0)&(ell[good]==ell[x]+1)).sum())
        r = int(L-ell[x])
        det[n]+=1; lost[l]+=1; coverdet[c]+=1
        rows[r,'failure'] += int(n==0)
        X = tuple(map(int,U[x]))
        samples.append((w,X))
        score = (n==0,-n,l,-c,-r)
        if bestscore is None or score>bestscore:
            bestscore = score
            z = above[x]
            def entry(v):
                return (tuple(map(int,U[v])), int(ell[v]), int(Q[v]+L))
            best = dict(w=entry(top), x=entry(x), witness=entry(z),
                        maximal_up=sorted(entry(v) for v in good),
                        blocked_positive_up=sorted(entry(v) for v in up
                                                   if Q[v]>0 and not maxJ[v]))

names = ('all','max','zero','test','failure')
summary = lambda ranks: tuple(sum(rows[r,s] for r in ranks) for s in names)
assert summary(range(8))==(181991,36580,15856,0,0)
print("unique union vertices:",N,"tops:",len(tops),"tops needing detection:",active)
print("columns:",names)
for r in range(max(k[0] for k in rows)+1):
    print(r,*summary([r]))
print("complete ideals:",summary(range(23)))
print("detectors:",sorted(det.items()),"blocked positives:",sorted(lost.items()),
      "cover detectors:",sorted(coverdet.items()))
print("best (window,length,full degree):",best)
print("first exercised pairs:",samples[:4])
```
