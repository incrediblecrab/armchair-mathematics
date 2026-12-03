```python
from itertools import product, combinations, permutations
from functools import lru_cache
from collections import Counter
import numpy as np

# If two size-two cells of the same actual direction d are split, the
# projected signed difference must lie in H_d. In fact EVERY H_d is a
# cap. Three admissible quotas on a line therefore force an exact linear
# relation on the projected cell midpoints, even across different quotas.
p5 = 3**np.arange(5)
v = np.arange(243)[:,None]//p5%3
V = np.column_stack((v,-v.sum(axis=1)%3))
U = (V==1).sum(axis=1)==(V==2).sum(axis=1)
assert U.sum()==141
roots=(1,4,14,40,121,125)
per=np.array(list(permutations(range(6))))
all_dirs=set()
for d in roots:
    im=V[d][per][:,:5]
    all_dirs.update(map(int,np.minimum(im@p5,((-im)%3)@p5)))
    i=np.flatnonzero(v[d])[0]
    q=np.delete((v-v[:,i,None]*int(v[d,i])*v[d])%3,i,axis=1)
    H=set(range(81))-set(map(int,q[U]@(3**np.arange(4))))
    coords=np.arange(81)[:,None]//(3**np.arange(4))%3
    assert all(int(((-coords[a]-coords[b])%3)@(3**np.arange(4))) not in H
               for a,b in combinations(H,2))
assert len(all_dirs)==121

Y=np.array([(i%3,i//3) for i in range(9)])
Ygroup=np.array([((a*Y[:,0]+b*Y[:,1]+u)%3+3*((c*Y[:,0]+d*Y[:,1]+w)%3))
                 for a,b,c,d in product(range(3),repeat=4) if (a*d-b*c)%3 for u,w in Y])
pw=32**np.arange(9,dtype=np.int64)
imgs=pw[Ygroup]
def hist(n,k,b):
    if k==1:
        if n<=b: yield (n,)
        return
    for i in range(max(0,n-(k-1)*b),min(n,b)+1):
        for h in hist(n-i,k-1,b): yield (i,)+h
half=np.array(list(hist(9,9,9)),dtype=np.int16)
half=half[np.all(half@Y%3==0,axis=1)]
@lru_cache(None)
def parts(n):
    if n==0: return ((),)
    out=[]
    for a in parts(n-1):
        out.append(a+(1<<(n-1),))
        for i in range(len(a)):
            out.append(a[:i]+(a[i]|(1<<(n-1)),)+a[i+1:])
    return tuple(out)

def killed(cells,js):
    c=len(cells)
    tri=[t for t in combinations(range(c),3) if not np.any(Y[[cells[i] for i in t]].sum(axis=0)%3)]
    if not tri: return False,0,None
    # j,j',j'' can be realized with IDENTICAL outside choices whenever
    # their C-counts have the same integer sum and transverse sum.
    cp=np.unique(js[:,cells],axis=0)
    cp=cp[(cp==1).sum(axis=1)>=2]
    sums=cp.sum(axis=1)*9+(cp@Y[list(cells)]%3)@[1,3]
    blocks=[cp[sums==k] for k in set(map(int,sums))]
    # A quota j has signed contribution 2*(j-1) times each midpoint.
    # Dropping the common translation and scalar preserves collinearity.
    image=np.eye(c,dtype=np.int16)
    num=0
    while True:
        forbidden=image[[list(t) for t in tri]].sum(axis=1)%3
        zz=np.flatnonzero(np.all(forbidden==0,axis=1))
        if len(zz):
            # The three d-fibers have projected midpoints summing to zero.
            # Picking one endpoint from each attains any value along d,
            # hence the original W would contain a forbidden affine line.
            return True,num,tuple(cells[i] for i in tri[int(zz[0])])
        p=3**np.arange(image.shape[1])
        vec=np.arange(3**len(p),dtype=np.int32)[:,None]//p%3
        rel=None
        for b in sorted(blocks,key=len,reverse=True):
            ids=np.unique((b@image%3)@p)
            if len(ids)<3: continue
            vs=vec[ids]
            inside=np.zeros(len(vec),dtype=bool)
            inside[ids]=True
            for i in range(len(ids)-2):
                hits=np.flatnonzero(inside[((-vs[i]-vs[i+1:])%3)@p])
                if len(hits):
                    rel=(vs[i]-vs[i+1+int(hits[0])])%3
                    break
            if rel is not None: break
        if rel is None: return False,num,None
        pivot=int(np.flatnonzero(rel)[0])
        image=np.delete((image-image[:,pivot,None]*int(rel[pivot])*rel)%3,pivot,axis=1)
        num+=1

seen=set(); labels=Counter(); weights=Counter(); stats=Counter(); still=[]
for b in range(2,19):
    for tail in hist(18-b,8,b):
        pp=(b,)+tail
        if int(pw@pp) in seen or np.any(pp@Y%3): continue
        orb=set(map(int,imgs@pp));seen.update(orb)
        p=np.array(pp); js=half[np.all(half<=p,axis=1)]
        ts=np.minimum(js,p-js).sum(axis=1)
        tmax=int(ts.max())
        if tmax<6: continue
        tiny=tuple(map(int,np.flatnonzero(p==2)))
        rules={(sum(1<<i for i,x in enumerate(tiny) if row[x]==1),int(t))
               for row,t in zip(js,ts) if t>=6}
        legal=[]
        for part in parts(len(tiny)):
            for mask,t in rules:
                counts=[(C&mask).bit_count() for C in part]
                if max(counts,default=0)<t-3 or sum(n>=2 for n in counts)>1:
                    break
            else: legal.append(part)
        if not legal:
            labels['dominance']+=1;weights['dominance']+=len(orb)
            continue
        stab=Ygroup[np.all(p[Ygroup]==p,axis=1)]
        memo={}
        def test(C):
            cells=tuple(x for i,x in enumerate(tiny) if C>>i&1)
            key=min(tuple(sorted(map(int,a))) for a in stab[:,cells])
            if key not in memo:
                memo[key]=killed(key,js)
                dead,r,_=memo[key]
                stats[len(key),dead,r]+=1
            return memo[key][0]
        openpart=None
        for part in legal:
            if not any(test(C) for C in sorted(part,key=int.bit_count,reverse=True)
                       if C.bit_count()>=3):
                openpart=part; break
        label='open' if openpart is not None else 'forced cap line'
        labels[label]+=1;weights[label]+=len(orb)
        if openpart is not None: still.append((pp,tmax,len(legal),openpart))
        else:
            print("forced cap line:",pp,"max slots",tmax,"partitions",len(legal),
                  "certificate example",next((k,r,tr) for k,(dead,r,tr) in memo.items() if dead),
                  flush=True)
assert len(seen)==173611 and sum(labels.values())==587
print("long profiles: orbit/labeled counts",[(k,labels[k],weights[k]) for k in sorted(labels)])
print("tested direction classes (number of cells, killed, forced rank):",sorted(stats.items()))
print("not excluded here (profile,max slots,legal partitions,one open partition):",still)
```
