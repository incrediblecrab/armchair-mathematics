```python
from itertools import permutations, combinations
from collections import Counter
import hashlib, random
import numpy as np

I = tuple(range(25))
K = (0,1,3,11,12)
edges = list(combinations(I,2))
T = [tuple(y if z==x else x if z==y else z for z in I) for x,y in edges]
def prod(p,q): return tuple(q[x] for x in p)
def inv(p): return tuple(p.index(x) for x in range(len(p)))
def length(p):
    seen=set()
    n=len(p)
    for x in range(len(p)):
        if x not in seen:
            n-=1
            while x not in seen:
                seen.add(x)
                x=p[x]
    return n
def embed(p,U):
    v=list(I)
    for j,x in enumerate(U): v[x]=U[p[j]]
    return tuple(v)
A=[p for p in permutations(range(5)) if length(p)%2==0]
ix={p:j for j,p in enumerate(A)}
J=[embed(p,K) for p in A]
D=[tuple((a*(x%7)+b)%7+7*(x//7) if x<14 else x for x in I)
   for a in range(1,7) for b in range(7)]
def relmin4(L):
    Z=np.array([embed(p,L) for p in A],dtype=np.uint8)
    group=Z[:,np.array(J,dtype=np.uint8)].reshape(-1,25)
    for d in D:
        if d==I: continue
        di=np.array(inv(d),dtype=np.uint8)
        close=group[np.count_nonzero(group!=d,axis=1)<=8]
        if any(length(row)<=4 for row in di[close].tolist()): return False
    return True
def add(x,y): return (x%5+y%5)%5+5*((x//5+y//5)%5)
def mul(x,y): return (x%5*(y%5)+2*(x//5)*(y//5))%5+5*((x%5*(y//5)+(x//5)*(y%5))%5)
H=[]
for x,y in edges:
    d=add(x,mul(4,y))
    H.append(tuple(add(mul(mul(d,d),s),mul(3,add(x,y))) for s in I))
assert len(set(H))==300 and min(sum(x!=y for x,y in zip(I,h)) for h in H if h!=I)==24

# Seek two interacting A5 factors while retaining all 42 original anchors.
# At most 15 labels are used before the transpositions and affine phases.
tested=0
L=None
for U in combinations([x for x in range(15) if x not in K],5):
    tested+=1
    if relmin4(U):
        L=U
        break
print("supports tested",tested,"compatible second support",L,flush=True)
if L is not None:
    Z=[embed(p,L) for p in A]
    diag=np.array([prod(j,z) for j,z in zip(J,Z)],dtype=np.uint8)
    # Slot (c,j) transforms under (a,b) as (c,a*j*b^-1).
    # At identity phase in a packet, an edge in slot j gives the
    # full diagonal-left orbit of j^-1*t.
    B=np.array([[prod(inv(j),t) for j in J] for t in T],dtype=np.uint8)
    O=B[:,:,diag]
    assert O.shape==(300,60,60,25)
    def internal(U):
        return [i for i,(x,y) in enumerate(edges) if x in U and y in U]
    ik,il=internal(K),internal(L)
    def restrict(p,U): return tuple(U.index(p[x]) for x in U)
    fixed={}
    for t in ik:
        fixed[ix[restrict(prod(T[t],T[ik[0]]),K)]]=t
    for t in il:
        fixed[60+ix[restrict(prod(T[il[0]],T[t]),L)]]=t
    assert len(fixed)==20
    rng=random.Random(250043)
    free=[j for j in range(300) if j not in fixed]
    pool=[t for t in range(300) if t not in fixed.values()]
    rng.shuffle(pool)
    slot=[fixed.get(j,-1) for j in range(300)]
    for j,t in zip(free,pool): slot[j]=t

    def badmask(d): return (d>0)&(d<=4)
    def badpairs():
        out=[]
        for c in range(5):
            s=60*c
            orb=O[slot[s:s+60],np.arange(60)]
            for j in range(1,60):
                d=np.count_nonzero(orb[:j]!=B[slot[s+j],j],axis=2)
                out.extend((s+int(k),s+j) for k in np.flatnonzero(badmask(d).any(axis=1)))
        return out
    def safe(j,t,exclude):
        s=j//60*60
        ids=[i for i in range(s,s+60) if i!=j and i!=exclude]
        ds=np.count_nonzero(O[[slot[k] for k in ids],np.array(ids)%60]!=B[t,j%60],axis=2)
        return not badmask(ds).any()
    bad=badpairs()
    print("initial bad slot pairs",len(bad),flush=True)
    for step in range(400):
        if not bad: break
        u,v=rng.choice(bad)
        movable=[j for j in (u,v) if j not in fixed]
        assert movable, ("pinned conflict",u,v)
        i=rng.choice(movable)
        choices=free.copy()
        rng.shuffle(choices)
        for j in choices:
            if i==j or not safe(i,slot[j],j) or not safe(j,slot[i],i): continue
            if i//60==j//60:
                d=np.count_nonzero(O[slot[i],j%60]!=B[slot[j],i%60],axis=1)
                if badmask(d).any(): continue
            slot[i],slot[j]=slot[j],slot[i]
            break
        else:
            j=rng.choice(free)
            slot[i],slot[j]=slot[j],slot[i]
        bad=badpairs()
    print("final bad slot pairs",len(bad),"repair steps",step,flush=True)
    if not bad:
        s=np.array(slot).reshape(5,60)
        mt=np.array([[ix[prod(a,b)] for b in A] for a in A])
        iv=[ix[inv(p)] for p in A]
        verified=0
        for a in range(60):
            for b in range(60):
                offsets=s[:,mt[mt[a,:],iv[b]]].ravel()
                assert np.array_equal(np.sort(offsets),np.arange(300))
                verified+=1
        counts=[]
        mind=[]
        for c in range(5):
            W=np.unique(O[s[c],np.arange(60)].reshape(-1,25),axis=0)
            counts.append(len(W))
            # Compare each representative to all distinct orbit elements;
            # the diagonal group preserves Hamming distance.
            ds=[np.count_nonzero(W!=B[t,j],axis=1) for j,t in enumerate(s[c])]
            mind.append(min(int(d[d>0].min()) for d in ds))
        assert min(mind)>4
        centers=42*60*sum(counts)
        assert centers==42*3600*(300-20+2)
        print("identity-phase distinct centers per packet",counts,"minimum distances",mind)
        print("exact odd rows",42*verified,"centers",centers,"odd products",300*centers)
        print("slot",",".join(map(str,slot)))
```
