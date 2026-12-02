```python
import itertools as it
from collections import Counter, defaultdict
import numpy as np

# Audit the marked representatives against the full PΓL(3,9) stabilizers.
add = np.array([[(x%3+y%3)%3 + 3*((x//3+y//3)%3) for y in range(9)]
                for x in range(9)], np.uint8)
mul = np.array([[(x%3*(y%3)-x//3*(y//3))%3 + 3*((x%3*(y//3)+x//3*(y%3))%3)
                 for y in range(9)] for x in range(9)], np.uint8)
neg = np.array([(-x)%3+3*((-(x//3))%3) for x in range(9)],np.uint8)
inv = np.array([0]+[int(np.flatnonzero(mul[x]==1)[0]) for x in range(1,9)],np.uint8)
ix = np.arange(9)
fr = mul[ix,mul[ix,ix]]
P = np.array([v for v in it.product(range(9),repeat=3)
              if next((x for x in v if x),0)==1],np.uint8)
def enc(v):
    a,b,c=np.moveaxis(v.astype(np.int16),-1,0)
    return a+9*b+81*c
lookup=np.full(729,-1,np.int16)
for s in range(1,9): lookup[enc(mul[P,s])]=np.arange(91)
def dot(a,b):
    v=mul[a,b]
    return add[add[v[...,0],v[...,1]],v[...,2]]
def cross(a,b):
    i,j=[1,2,0],[2,0,1]
    return add[mul[a[...,i],b[...,j]],neg[mul[a[...,j],b[...,i]]]]
inc=dot(P[:,None,:],P[None,:,:])==0
nb=np.nonzero(inc)[1].reshape(91,10)
assert np.array_equal(inc,inc.T)
join=np.full((91,91),-1,np.int16)
for j,row in enumerate(nb): join[np.ix_(row,row)]=j
lines=[sum(1<<int(i) for i in row) for row in nb]
def pts(m):
    return [i for i in range(91) if m>>i&1]

def decorated(kind):
    if kind=="B":
        base=sum(1<<i for i,p in enumerate(P) if max(p)<3)
        fs=[lambda a,b,c:(b,c,a),lambda a,b,c:(b,a,c),
            lambda a,b,c:(add[a,b],b,c),lambda a,b,c:(mul[2,a],b,c)]
    else:
        z=4
        assert mul[mul[z,z],mul[z,z]]==2
        base=sum(1<<i for i,(a,b,c) in enumerate(P) if mul[a,c]==mul[b,b])
        fs=[lambda a,b,c:(add[add[a,mul[2,b]],c],add[b,c],c),
            lambda a,b,c:(mul[mul[z,z],a],mul[z,b],c),lambda a,b,c:(c,b,a)]
    fs.append(lambda a,b,c:fr[[a,b,c]])
    gen=np.array([lookup[enc(np.array([f(*p) for p in P]))] for f in fs],np.uint8)
    queue=[np.arange(91,dtype=np.uint8)]; seen={queue[0].tobytes()}
    for h in queue:
        for v in gen[:,h]:
            key=v.tobytes()
            if key not in seen: seen.add(key); queue.append(v.copy())
    G=np.stack(queue)
    assert len(G)==(11232 if kind=="B" else 1440)
    L=join[G[:,nb[:,0]],G[:,nb[:,1]]]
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
                if m not in cases:
                    cases[m]=np.unique(G[np.ix_(sub,pts(m))].min(axis=0))
            register(D,fixed)
            seenpt=set()
            for i in range(91):
                if i not in seenpt:
                    imgs=G[fixed,i]; seenpt.update(map(int,imgs))
                    register(D^(1<<i),fixed[imgs==i])
        assert len(used)==(1,91,4095)[k]
    return cases

class Config:
    def __init__(self,m):
        self.p=np.array(pts(m),np.int16)
        self.keep=np.zeros(91,bool); self.keep[self.p]=True
        pc=self.keep.astype(np.int16); lc=np.zeros(91,np.int16)
        def refine(c,other):
            rows=np.column_stack([c,np.sort(other[nb],axis=1)])
            return np.unique(rows,axis=0,return_inverse=True)[1].ravel()
        while True:
            pn,ln=refine(pc,lc),refine(lc,pc)
            stop=pn.max()==pc.max() and ln.max()==lc.max()
            pc,lc=pn,ln
            if stop: break
        self.pc=pc; self.sig=(tuple(np.bincount(pc)),tuple(np.bincount(lc)),len(self.p))
        sizes=np.bincount(pc)
        order=sorted(map(int,self.p),key=lambda p:(sizes[pc[p]],pc[p],p))
        for a,b,c in it.combinations(order,3):
            if inc[join[a,b],c]: continue
            excluded=inc[join[a,b]]|inc[join[a,c]]|inc[join[b,c]]
            d=next((v for v in order if not excluded[v]),None)
            if d is not None: break
        else: raise AssertionError("no frame")
        frame=[a,b,c,d]
        self.colors=pc[frame]
        a,b,c,d=P[frame]
        dual=np.stack([cross(b,c),cross(c,a),cross(a,b)])
        self.coords=mul[dot(P[self.p,None,:],dual[None,:,:]),inv[dot(d,dual)]]

    def maps(self,Y,first):
        # A semilinear map is fixed by the four frame images and Frobenius bit.
        cand=[Y.p[Y.pc[Y.p]==col] for col in self.colors]
        frames=it.product(*cand); answers=[]
        while batch:=list(it.islice(frames,1024)):
            ids=np.array(batch,np.int16)
            a,b,c,d=np.moveaxis(P[ids],1,0)
            ab,bc,ca=cross(a,b),cross(b,c),cross(c,a)
            k=np.stack([dot(d,bc),dot(d,ca),dot(d,ab)],axis=1)
            ok=(dot(c,ab)!=0)&np.all(k!=0,axis=1)
            if not np.any(ok): continue
            v=mul[k[ok,:,None],P[ids[ok,:3]]]
            for u in (self.coords,fr[self.coords]):
                image=add[add[mul[u[None,:,0,None],v[:,None,0,:]],mul[u[None,:,1,None],v[:,None,1,:]]],
                          mul[u[None,:,2,None],v[:,None,2,:]]]
                img=lookup[enc(image)]
                assert np.all(img>=0)
                hit=img[Y.keep[img].all(axis=1)]
                if len(hit):
                    if first: return hit[0]
                    answers.append(hit)
        return np.concatenate(answers) if answers else None

order=2*(9**3-1)*(9**3-9)*(9**3-81)//8
buckets=defaultdict(list); records=[]
for kind in ("B","C"):
    cases=decorated(kind)
    assert (len(cases),sum(map(len,cases.values())))==((96,1324) if kind=="B" else (408,7914))
    for m,marks in cases.items():
        X=Config(m)
        for nr in buckets[X.sig]:
            Y,lab,families,stab=records[nr]
            img=X.maps(Y,True)
            if img is not None: break
        else:
            maps=X.maps(X,False)
            assert maps is not None
            stab=len(maps); assert order%stab==0
            lab=np.full(91,-1,np.int16); lab[X.p]=maps.min(axis=0)
            ids,n=np.unique(lab[X.p],return_counts=True)
            assert all(stab%int(t)==0 for t in n)
            families=set()
            buckets[X.sig].append(len(records))
            records.append((X,lab,families,stab)); img=X.p
        families.add(kind)
        pos=np.searchsorted(X.p,marks)
        assert np.array_equal(X.p[pos],marks)
        assert set(lab[img[pos]])==set(lab[img])
    part=[rec for rec in records if kind in rec[2]]
    print(kind,"full semilinear D orbits",len(part),"marked orbits",
          sum(len(set(lab[X.p])) for X,lab,_,_ in part),flush=True)
print("shared D classes",sum(len(s)>1 for _,_,s,_ in records),
      "union D classes",len(records),
      "union marked classes",sum(len(set(lab[X.p])) for X,lab,_,_ in records))
print("union labelled D and (D,spread line) counts",
      sum(order//stab for _,_,_,stab in records),
      sum(len(X.p)*(order//stab) for X,_,_,stab in records))
```
