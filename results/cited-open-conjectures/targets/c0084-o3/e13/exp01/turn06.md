```python
import itertools as it
import hashlib, time
from collections import Counter
import numpy as np

# Audit the unbounded interval oracle used by the obstruction search.
# Use all 264 orientations, without identifying inverses.
start=time.monotonic()
E=(1,2,3); O=(0,0,0)
def act(g,p): return tuple(p[i-1] if i>0 else -p[-1-i] for i in g)
def inv(g): return tuple(g.index(i)+1 if i in g else -1-g.index(-i) for i in E)
def dot(a,b): return sum(i*j for i,j in zip(a,b))
def pos(r): return next(i for i in r if i)>0
G=sorted(tuple(a*b for a,b in zip(p,s)) for p in it.permutations(E) for s in it.product((-1,1),repeat=3))
gi={g:i for i,g in enumerate(G)}
R=[r for r in it.product((-1,0,1),repeat=3) if r!=O]
A=[r for r in R if pos(r) and dot(r,r)<=2]
S=[((1,1,0),(-2,-1,3)),(O,(2,1,3)),(O,(1,3,2)),(O,(1,2,-3))]
old={E,*[f for _,f in S[1:]]}
factors=[g for g in G if g not in old]
V=[tuple(d*(i==j) for j in range(3)) for i in range(3) for d in (-2,2)]
neg={g:[int(not pos(act(inv(g),a))) for a in A] for g in G}
def length(p,g): return sum(abs(dot(a,p)-e) for a,e in zip(A,neg[g]))
def word(p,g):
    out=[]
    while (l:=length(p,g)):
        for s,(b,f) in enumerate(S):
            z=tuple(x+y for x,y in zip(b,act(f,p))); h=act(f,g)
            if length(z,h)==l-1:
                out.append(s); p,g=z,h; break
        else: raise AssertionError
    return out

# Direct subword oracle. Reject any transition escaping the allocated
# lattice region rather than silently dropping the resulting element.
pts=[p for p in it.product(range(-6,7),repeat=3) if sum(p)%2==0 and sum(map(abs,p))<=6]
pt={p:i for i,p in enumerate(pts)}
step=np.empty((4,len(pts)*48),np.int32)
for s,(b,f) in enumerate(S):
    fg=np.array([gi[act(f,g)] for g in G])
    for i,p in enumerate(pts):
        z=tuple(x+y for x,y in zip(b,act(f,p)))
        step[s,48*i:48*i+48]=48*pt[z]+fg if z in pt else -1
def subwords(wd):
    ids=np.array([48*pt[O]+gi[E]],np.int32)
    for s in reversed(wd):
        image=step[s,ids]
        assert image.min()>=0
        ids=np.union1d(ids,image)
    return ids

rr=np.array(R,np.int16); projections=np.array(pts,np.int16)@rr.T
H=[]; blocks=[]; total=0; seeddigest=hashlib.sha256()
for v in V:
    ids=subwords(word(v,E))
    blocks.append([(pts[i//48],G[i%48]) for i in ids])
    assert max(sum(map(abs,k)) for k,f in blocks[-1])<=2
    assert length(v,E)==sum(abs(dot(a,v)) for a in A)==10
    hh=[]
    for h in factors:
        p=tuple(3*i for i in v)
        wd=word(p,h)
        # Each nonconstant absolute-value term has already reached its
        # final slope, hence this length difference holds at every n>=3.
        assert length(tuple(4*i for i in v),h)==len(wd)+10
        ids=subwords(wd); total+=len(ids)
        active=np.zeros((len(pts),48),bool); active.flat[ids]=True
        bounds=np.stack([projections[active[:,g]].max(axis=0) for g in range(48)])
        assert np.array_equal(active,(projections[:,None,:]<=bounds).all(axis=2))
        hh.append(bounds-6)
        seeddigest.update(np.packbits(active,bitorder="little").tobytes())
    H.append(hh)
H=np.asarray(H,np.int8)
assert H.min()==-4 and H.max()==0

# Check P_(n+1) = union_{(k,f)<=t_v} (k,f) P_n, all n>=3.
# Both sides are empty at d=n+1-|p|_1/2<0 since |k|_1<=2.
# For d>=3 both contain every orientation (the identity block suffices).
# At d=0,1,2 membership of the preimage uses d'=n-|p-k|_1/2
# and f^{-1}(p-k) clipped coordinatewise at magnitude 4:
# 2d'+sum_i (1-r_i sign(p'_i))|p'_i|+c(r) >= 0.
# Negative d' is always outside. Clipping each original magnitude >=8
# to 8 or 9 according to parity preserves all these data, since
# |k_i|<=2; it also preserves the condition n>=3.
def box(K):
    return np.array(list(it.product(range(-K,K+1),repeat=3)),np.int16)
def id4(z):
    z=np.clip(z,-4,4)+4
    return 81*z[:,0]+9*z[:,1]+z[:,2]
small=box(4)
p=box(9); p=p[(p.sum(axis=1)%2)==0]
mass=abs(p).sum(axis=1,dtype=np.int16)
rows,ix=np.unique(H.reshape(-1,26),axis=0,return_inverse=True)
ix=ix.reshape(6,44,48)
mb=np.empty((3,len(small),len(rows)),bool)
for d in range(3):
    sl=2*d+abs(small).sum(axis=1)[:,None]-small@rr.T
    mb[d]=(sl[:,None,:]+rows[None,:,:]>=0).all(axis=2)
count=0; tests=0; trans_tests=0
for iv,block in enumerate(blocks):
    lookup=np.zeros((3,len(small),48),np.uint64)
    for j in range(44):
        lookup |= mb[:,:,ix[iv,j]].astype(np.uint64)<<np.uint64(j)
    tiles=[]
    for k,f in block:
        fi=inv(f); v=p-np.array(k,np.int16)
        z=v[:,[abs(i)-1 for i in fi]]*np.sign(fi)[None,:]
        diff=mass-abs(z).sum(axis=1)
        assert not np.any(diff%2) and max(abs(diff))<=2
        tiles.append((diff//2-1,id4(z),np.array([gi[act(fi,g)] for g in G])))
    for d in range(3):
        live=(2*d+mass>=8)
        out=np.zeros((len(p),48),np.uint64)
        for offset,iz,fg in tiles:
            ds=d+offset
            used=live&(ds>=0)
            out[used] |= lookup[ds[used,None],iz[used,None],fg[None,:]]
            trans_tests+=int(used.sum())
        target=lookup[d,id4(p)]
        count+=np.count_nonzero(out[live]!=target[live])
        tests+=int(live.sum())*48*44
assert count==0
print("seed intervals / total vertices by direct subwords:",6*44,total)
print("seed membership SHA-256:",seeddigest.hexdigest())
print("translation-block sizes:",[len(b) for b in blocks])
print("distinct offsets:",sorted(set(map(int,H.ravel()))))
print("nontrivial induction comparisons (including orientation/family):",tests)
print("block preimage rows evaluated (orientation/family packed):",trans_tests)
print("seed and all-parameter induction mismatches:",count)
print("seconds:",round(time.monotonic()-start,2))
```
