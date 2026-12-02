```python
import itertools as it
import math
from collections import Counter, defaultdict
import numpy as np

# Audit the ternary coverage under the full PΓL(3,9), not just the
# subgroup preserving the distinguished seed, adjoined lines and toggle.
Q = 9
A = np.array([[(x%3+y%3)%3 + 3*((x//3+y//3)%3) for y in range(Q)]
              for x in range(Q)], np.uint8)
M = np.array([[(x%3*(y%3)-x//3*(y//3))%3 + 3*((x%3*(y//3)+x//3*(y%3))%3)
               for y in range(Q)] for x in range(Q)], np.uint8)
neg = np.array([(-x%3) + 3*(-(x//3)%3) for x in range(9)],np.uint8)
inv = np.array([0]+[int(np.flatnonzero(M[x]==1)[0]) for x in range(1,9)],np.uint8)
frob = M[np.arange(9), M[np.arange(9),np.arange(9)]]
P = np.array([v for v in it.product(range(9),repeat=3) if next((x for x in v if x),0)==1],np.uint8)
idx = {tuple(v):i for i,v in enumerate(P)}
def enc(v):
    return v[...,0].astype(np.int32)+9*v[...,1].astype(np.int32)+81*v[...,2].astype(np.int32)
lookup = np.full(729,-1,np.int16)
for s in range(1,9):
    lookup[enc(M[P,s])] = np.arange(91)
def dot(a,b):
    v=M[a,b]
    return A[A[v[...,0],v[...,1]],v[...,2]]
def cross(a,b):
    i=[1,2,0]; j=[2,0,1]
    return A[M[a[...,i],b[...,j]],neg[M[a[...,j],b[...,i]]]]
inc=dot(P[:,None,:],P[None,:,:])==0
neighbors=np.nonzero(inc)[1].reshape(91,10)
assert np.array_equal(inc,inc.T)
join=np.full((91,91),-1,np.int16)
for j,row in enumerate(neighbors): join[np.ix_(row,row)]=j
lines=[sum(1<<int(i) for i in row) for row in neighbors]
def bits(m):
    while m:
        u=m&-m; yield u.bit_length()-1; m^=u
def perm(fun):
    return lookup[enc(np.array([fun(*v) for v in P],np.uint8))].astype(np.uint8)

def decorated(kind):
    z=4
    assert M[M[z,z],M[z,z]]==2
    fs=[lambda a,b,c:(b,c,a),lambda a,b,c:(b,a,c),
        lambda a,b,c:(A[a,b],b,c),lambda a,b,c:(M[2,a],b,c)] if kind=="B" else [
        lambda a,b,c:(A[A[a,M[2,b]],c],A[b,c],c),lambda a,b,c:(M[M[z,z],a],M[z,b],c),
        lambda a,b,c:(c,b,a)]
    fs.append(lambda a,b,c:tuple(frob[[a,b,c]]))
    gen=np.array([perm(f) for f in fs])
    queue=[np.arange(91,dtype=np.uint8)]; seen={queue[0].tobytes()}
    for h in queue:
        for v in gen[:,h]:
            k=v.tobytes()
            if k not in seen: seen.add(k); queue.append(v.copy())
    G=np.stack(queue)
    assert len(G)==(11232 if kind=="B" else 1440)
    L=join[G[:,neighbors[:,0]],G[:,neighbors[:,1]]]
    base=sum(1<<i for i,(a,b,c) in enumerate(P) if
             (max(a,b,c)<3 if kind=="B" else M[a,c]==M[b,b]))
    cases={}
    for k in range(3):
        used=set()
        for choice in it.combinations(range(91),k):
            if choice in used: continue
            if k:
                ims=np.sort(L[:,choice],axis=1)
                used.update(map(tuple,np.unique(ims,axis=0)))
                fixed=np.flatnonzero(np.all(ims==choice,axis=1))
            else: used.add(()); fixed=np.arange(len(G))
            D=base
            for i in choice: D|=lines[i]
            def register(m,sub):
                if m in cases: return
                pts=list(bits(m))
                reps=np.unique(G[np.ix_(sub,pts)].min(axis=0))
                cases[m]=list(map(int,reps))
            register(D,fixed)
            seenpt=set()
            for i in range(91):
                if i not in seenpt:
                    imgs=G[fixed,i]; seenpt.update(map(int,imgs))
                    register(D^(1<<i),fixed[imgs==i])
        assert len(used)==math.comb(91,k)
    return cases

class Config:
    def __init__(self,m):
        self.m=m
        self.pts=np.array(list(bits(m)),np.int16)
        self.keep=np.zeros(91,bool); self.keep[self.pts]=1
        pc=self.keep.astype(np.int16); lc=np.zeros(91,np.int16)
        def refine(c,other):
            t=np.column_stack([c,np.sort(other[neighbors],axis=1)])
            return np.unique(t,axis=0,return_inverse=True)[1].ravel()
        while True:
            pn,ln=refine(pc,lc),refine(lc,pc)
            stop=(pn.max()==pc.max() and ln.max()==lc.max())
            pc,lc=pn,ln
            if stop: break
        self.pc=pc; self.sig=(tuple(np.bincount(pc)),tuple(np.bincount(lc)),len(self.pts))
        sizes=np.bincount(pc)
        order=sorted(map(int,self.pts),key=lambda p:(sizes[pc[p]],pc[p],p))
        def find():
            for a,b,c in it.combinations(order,3):
                if inc[join[a,b],c]: continue
                forbidden=inc[join[a,b]]|inc[join[a,c]]|inc[join[b,c]]
                for d in order:
                    if not forbidden[d]: return [a,b,c,d]
            raise ValueError("no projective frame")
        frame=find(); a,b,c,d=P[frame]
        self.colors=pc[frame]
        dual=np.stack([cross(b,c),cross(c,a),cross(a,b)])
        self.coords=M[dot(P[self.pts,None,:],dual[None,:,:]),inv[dot(d,dual)]]
    def maps_to(self,other,first=False):
        if self.sig!=other.sig: return None
        cand=[other.pts[other.pc[other.pts]==col] for col in self.colors]
        frames=it.product(*cand)
        answers=[]
        while True:
            ids=np.array(list(it.islice(frames,2048)),np.int16)
            if not len(ids): break
            a,b,c,d=np.moveaxis(P[ids],1,0)
            ab,bc,ca=cross(a,b),cross(b,c),cross(c,a)
            k=np.stack([dot(d,bc),dot(d,ca),dot(d,ab)],axis=1)
            ok=(dot(c,ab)!=0)&np.all(k!=0,axis=1)
            if not np.any(ok): continue
            v=M[k[ok,:,None],P[ids[ok,:3]]]
            for u in (self.coords,frob[self.coords]):
                image=A[A[M[u[None,:,0,None],v[:,None,0,:]],M[u[None,:,1,None],v[:,None,1,:]]],
                        M[u[None,:,2,None],v[:,None,2,:]]]
                img=lookup[enc(image)]
                assert np.all(img>=0)
                hit=img[other.keep[img].all(axis=1)]
                if len(hit):
                    if first: return hit[0]
                    answers.extend(hit)
        return np.stack(answers) if answers else None

cs={name:decorated(name) for name in ("B","C")}
assert [(len(v),sum(map(len,v.values()))) for v in cs.values()]==[(96,1324),(408,7914)]
totalorder=2*(9**3-1)*(9**3-9)*(9**3-81)//8
buckets=defaultdict(list)
records=[]
for name,rows in cs.items():
    nmarks=0
    for m,marks in rows.items():
        X=Config(m)
        for nr in buckets[X.sig]:
            Y,labels,families,stab=records[nr]
            image=X.maps_to(Y,first=True)
            if image is not None: break
        else:
            nr=len(records)
            maps=X.maps_to(X)
            assert maps is not None
            stab=len(maps); assert totalorder%stab==0
            labels=np.full(91,-1,np.int16)
            labels[X.pts]=maps.min(axis=0)
            # If D spans a Baer subplane, Frobenius can act trivially on D.
            # Count semilinear maps, not just distinct permutations on D.
            ids,counts=np.unique(labels[X.pts],return_counts=True)
            assert all(stab%int(n)==0 for n in counts)
            families=set()
            records.append((X,labels,families,stab)); buckets[X.sig].append(nr)
            image=X.pts
        families.add(name)
        markpos=np.searchsorted(X.pts,marks)
        assert np.array_equal(X.pts[markpos],marks)
        # Every orbit of the true stabilizer was actually tested in turn 3.
        allorbits=set(labels[image])
        assert set(labels[image[markpos]])==allorbits
        nmarks+=len(allorbits)
    retained=[rec for rec in records if name in rec[2]]
    print(name,"full stabilizer marked orbit count before D dedup",nmarks,
          "distinct D",len(retained),
          "distinct (D,p)",sum(len(set(lab[X.pts])) for X,lab,_,_ in retained),flush=True)
overlap=sum(len(fam)>1 for _,_,fam,_ in records)
print("cross-family shared D classes",overlap,"distinct in union",len(records),
      "marked in union",sum(len(set(lab[X.pts])) for X,lab,_,_ in records))
print("union D classes by cardinality",sorted(Counter(len(X.pts) for X,_,_,_ in records).items()))
print("labelled orbit sums",sum(totalorder//stab for _,_,_,stab in records),
      sum(len(X.pts)*(totalorder//stab) for X,_,_,stab in records))
```
