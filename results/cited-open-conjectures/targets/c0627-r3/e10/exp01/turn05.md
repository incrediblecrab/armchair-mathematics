```python
from itertools import product, combinations_with_replacement
from collections import Counter
from math import comb
import numpy as np

# Finish the 160 width-screen residuals for the exceptional prefix profile.
# Its three four-term fibres are all constant, hence zero after normalization.
V = np.array(list(product(range(5), repeat=4)), dtype=np.int16)
wt = np.array([125,25,5,1], dtype=np.int16)
add = (((V[:,None]+V)%5) @ wt).astype(np.intp)
sub = (((V[None,:]-V[:,None])%5) @ wt).astype(np.intp)
dirs = np.array([v for v in V if next((a for a in v if a), 0)==1])
kern = np.array([np.flatnonzero(V @ d % 5 == 0) for d in dirs])
def table(B, limit):
    D = np.zeros((625,limit+1),dtype=np.int64)
    D[0,0] = 1
    for i,g in enumerate(B):
        n = min(i+1,limit)
        D[:,1:n+1] += D[sub[g],:n]
    assert list(D.sum(axis=0)) == [comb(len(B),s) for s in range(limit+1)]
    return D

def shapes(n):
    out = {}
    for h in combinations_with_replacement(range(5),n):
        if n==7 and sum(h)%5:
            continue
        layers = [{0}]+[set() for _ in h]
        for g in h:
            for j in range(n,0,-1):
                layers[j].update((a+g)%5 for a in layers[j-1])
        if 0 not in layers[5]:
            out[h] = tuple(len(a)-1 for a in layers)
    return out

m = (7,4,4,4,5,1)
p = V[[0,125,25,5,30,155],:3]
pat = np.array(list(product(*(range(n+1) for n in m))),dtype=np.int16)
s = pat.sum(axis=1)
ix = (s>=6) & (s<=12)
pat,s = pat[ix],s[ix]
key = (s-6)*125 + ((pat@p)%5) @ np.array([25,5,1],dtype=np.int16)
planes = np.array([np.flatnonzero(V[::5,:3] @ d[:3] %5 == 0)
                   for d in dirs if d[3]==0])
def width_pass(w,z):
    score = np.array(w)[pat[:,0]] + np.array(z)[pat[:,4]]
    hit = np.bincount(key[score>=4],minlength=875).reshape(7,125)>0
    return hit.all(axis=1).any() or hit[4,planes].all(axis=1).any()

def scale(h,t):
    return tuple(sorted(a*t%5 for a in h))

def verify36(S):
    N = int(table(S,20)[0,20])
    proj_sum = 0
    for v in (V[S]@dirs.T%5).T:
        A = np.zeros((21,5),dtype=np.int64)
        A[0,0] = 1
        for g in v:
            A[1:] += np.roll(A[:-1],int(g),axis=1)
        proj_sum += int(A[20,0])
    assert N==0 and proj_sum==31*comb(36,20)
    print("COUNTEREXAMPLE vectors", V[S].tolist(), "N20",N,
          "projected count sum",proj_sum,flush=True)

def grow(B,F):
    counts,best = [1]+[0]*11, ()
    def walk(P,M,C):
        nonlocal best
        l=len(P)+1
        counts[l]+=len(C)
        if l>len(best):
            best=P+(int(C[0]),)
        if l==11:
            verify36(B+list(P)+[int(C[0])])
            raise SystemExit
        for i,g in enumerate(C):
            tail=C[i:]
            legal=tail[M[1,add[g,tail]]==0]
            if len(legal):
                walk(P+(int(g),),M[:-1]+M[1:][:,add[g]],legal)
    C=np.flatnonzero(F[0]==0)
    if len(C):
        walk((),F,C)
    D=table(B+list(best),20)
    assert D[0,20]==0 and D[:,19].min()>0
    return tuple(counts[:len(best)+2]),best,int(D[:,19].min())

H7,H5=shapes(7),shapes(5)
skip={(w,z):width_pass(w,z) for w,z in product(set(H7.values()),set(H5.values()))}
hist,trees=Counter(),Counter()
seen=set()
bestlen=-1
longest=None
for h,w in H7.items():
    for k,z in H5.items():
        if skip[w,z] or (h,k) in seen:
            continue
        orb={(scale(h,t),scale(k,t)) for t in range(1,5)}
        assert seen.isdisjoint(orb)
        seen.update(orb)
        B=list(h)+[125]*4+[25]*4+[5]*4+[30+v for v in k]+[155+(-sum(k))%5]
        D=table(B,25)
        assert not (V[B].sum(axis=0)%5).any() and D[0,5]==D[0,20]==0
        F=D[:,6:17].T.copy()
        assert np.array_equal(F,D[sub[:,0],19:8:-1].T)
        full=np.flatnonzero(F.min(axis=1)>0)
        if len(full):
            hist["full",int(full[0])+1]+=len(orb)
            continue
        nk=int(np.count_nonzero(F[4,kern].min(axis=1)>0))
        kind="kernel" if nk else "DFS only"
        hist[kind,0]+=len(orb)
        cnt,best,mn=grow(B,F)
        trees[kind,cnt]+=len(orb)
        if len(best)>bestlen:
            bestlen=len(best)
            longest=(h,k,V[list(best)].tolist(),cnt,mn)
assert len(seen)==sum(hist.values())==160
print("160 labelled residuals by exact exclusion",sorted(hist.items()))
print("avoiding extension counts for all residuals without a full layer, with multiplicities",
      sorted(trees.items()))
print("longest in that subfamily: normalized heights at 0 and 6, extension vectors, counts, least next N20",longest)
```
