```python
from itertools import product, permutations, combinations
from collections import Counter
import numpy as np

# All rank-seven full supports with four private tips, arbitrary relative
# position of a rank-five residual simplex. Do not prescribe its six axes.
# Across ALL profiles the total number of forbidden nonzero counts at
# isolated simplex vertices is sum(4-c_i)=6. A scaled scalar obstruction
# accounts for just one of these six labels, across every matching.
profiles=[(2,3,3,3,3,4),(3,3,3,3,3,3)]
iv=np.array([0,1,3,2,4],dtype=np.int16)
def images(rows,d):
    if len(rows)==6:
        if d==2: yield rows
        return
    opts=([(p,2) for p in product(range(5),repeat=2)] if d==2 else
          [((i,0),1) for i in range(5)]+[((0,1),2)] if d==1 else
          [((0,0),0),((1,0),1)])
    for p,r in opts: yield from images(rows+(p,),r)
P=np.array(list(images(((0,0),),0)),dtype=np.int16)
plane=np.array(list(product(range(5),repeat=2)),dtype=np.int16)
forms=np.array([(1,0)]+[(s,1) for s in range(5)],dtype=np.int16)
tv=plane@forms.T%5
bits=1<<np.arange(25,dtype=np.int32)
sizes=[]; extra=[]
for caps in profiles:
    C=np.array([a for a in product(*(range(c+1) for c in caps)) if sum(a)==10],
               dtype=np.int16)
    sizes.append(len(C)); ne=nh=0
    for k in range(0,len(P),128):
        p=P[k:k+128]; ss=C@p%5
        a=np.bitwise_or.reduce(bits[5*ss[:,:,0]+ss[:,:,1]],axis=1)
        holes=(a[:,None]&bits)==0
        pred=np.zeros_like(holes); f=p@forms.T%5
        for i,c in enumerate(caps):
            if c==4:continue
            o=np.delete(f,i,axis=1); z=o[:,0]
            cut=(o==z[:,None,:]).all(axis=1)&(f[:,i]!=z)
            for t in range(c+1,5):
                pred|=(cut[:,None,:]&(tv[None,:,:]==(t*(f[:,i]-z)%5)[:,None,:])).any(axis=2)
        assert not (pred&~holes).any()
        left=holes&~pred
        ne+=int(left.any(axis=1).sum()); nh+=int(left.sum())
    extra.append(ne)
    print("caps",caps,"layer",len(C),"exceptional kernels/holes beyond six labels",ne,nh,flush=True)

def match(t):
    if not t: yield ()
    else:
        for i in range(1,len(t)):
            for q in match(t[1:i]+t[i+1:]):
                yield ((t[0],t[i]),)+q
M=np.array(list(match(tuple(range(10)))),dtype=np.int16)
V=np.array(list(product(range(5),repeat=7)),dtype=np.int16)
w=5**np.arange(6,-1,-1,dtype=np.int32)
canon=((V*iv[V[np.arange(len(V)),np.argmax(V!=0,axis=1)],None])%5)@w
dirs=np.flatnonzero(canon==np.arange(len(V)))[1:]
Q=V[dirs]; qi=np.full(len(V),-1,dtype=np.int32);qi[dirs]=np.arange(len(Q))
u5=np.array([v for v in product(range(5),repeat=5) if any(v) and next(t for t in v if t)==1],
            dtype=np.int16)
w5=5**np.arange(4,-1,-1,dtype=np.int32)
V5=np.array(list(product(range(5),repeat=5)),dtype=np.int16)
can5=((V5*iv[V5[np.arange(3125),np.argmax(V5!=0,axis=1)],None])%5)@w5

def core_classes():
    T=np.array(list(product(range(5),repeat=3)),dtype=np.int16)
    base=(0,25,5,1)
    todo=set(combinations(sorted(set(range(125))-set(base)),2))
    order=np.array(list(permutations(range(6))))
    small=np.array([v for v in product(range(5),repeat=6) if sum(v)==5],dtype=np.int16)
    while todo:
        pair=min(todo); A=T[list(base+pair)]
        B=A[order]-A[order[:,0],None]
        a,b,c=(B[:,i] for i in (1,2,3))
        adj=np.stack([np.cross(b,c),np.cross(c,a),np.cross(a,b)],axis=2)
        det=(a*adj[:,:,0]).sum(axis=1)%5; ok=det!=0
        z=(((B[ok,4:,:]@adj[ok])%5)*iv[det[ok],None,None])%5
        orb=set(map(tuple,np.sort(z@np.array([25,5,1]),axis=1).tolist()))
        assert pair in orb and orb<=todo
        todo-=orb
        if not ((small@A%5)==0).all(axis=1).any():
            yield np.pad(A[-2:],((0,0),(4,0)))

def heavy(W):
    a=np.zeros((len(V),5),dtype=np.int32);a[W,0]=1;a=a.reshape((5,)*8)
    for k in range(7):
        a=np.moveaxis(a,k,0); b=np.empty_like(a)
        for t in range(5): b[t]=sum(np.roll(a[i],t*i,axis=-1) for i in range(5))
        a=np.moveaxis(b,0,k)
    h=a.reshape(-1,5)[dirs,0]
    order=np.argsort(-h,kind='stable')
    rank=np.empty(len(Q),dtype=np.int32);rank[order]=np.arange(len(Q))
    hs=h[order]; cutoff=len(W)+5*min(sizes)
    for i in range(len(order)-1):
        a=int(hs[i])
        if 6*a<cutoff:break
        end=np.searchsorted(-hs,-((cutoff-a+4)//5),side='right')
        js=order[i+1:end]
        for k in range(0,len(js),1024):
            j=js[k:k+1024]
            u=Q[order[i]]+np.arange(1,5,dtype=np.int16)[:,None,None]*Q[j]
            z=qi[canon[(u%5)@w]]
            ok=(rank[z]>rank[j]).all(axis=0)
            s=a+h[j[ok]]+h[z[:,ok]].sum(axis=0)-len(W)
            assert not (s%5).any()
            for v,n in zip(j[ok][s>=5*min(sizes)],s[s>=5*min(sizes)]//5):
                yield Q[order[i]],Q[v],int(n)

stats=[Counter() for p in profiles]; worst=[None]*len(profiles)
cores=list(core_classes());assert len(cores)==19
for X in cores:
    F=np.vstack((np.zeros((1,7),dtype=np.int16),np.eye(7,dtype=np.int16),X))
    B=Q@F.T%5
    eq={}
    for i,j in combinations(range(10),2):
        eq[i,j]=int.from_bytes(np.packbits(B[:,i]==B[:,j],bitorder='little').tobytes(),'little')
    dual=[]; primal=[]
    for m in M:
        mask=(1<<len(Q))-1
        for i,j in m:mask&=eq[int(i),int(j)]
        if mask.bit_count()!=6:continue
        row=[]
        while mask:
            t=mask&-mask;row.append(t.bit_length()-1);mask^=t
        dual.append(row);primal.append(F[m[:,0]]-F[m[:,1]])
    E=np.array(primal,dtype=np.int16)
    hit=np.zeros(len(V),dtype=bool)
    for k in range(0,len(E),80):
        a=((u5@E[k:k+80])%5)@w
        hit[canon[a]]=True
    hit[0]=True
    center=(-2*F.sum(axis=0))%5
    # Residual sum s is successful iff s-center is in the matching union.
    W=((V[~hit[canon]]+center)%5)@w
    normals=Q[np.array(dual)]
    value=(normals@center)%5
    for l,m,n in heavy(W):
        # Restriction to H = quotient of dual by <l,m>. Row-reduce the
        # latter and use the five free columns as coordinates on H*.
        p=int(np.flatnonzero(l)[0])
        b=(m-m[p]*l)%5
        q=int(np.flatnonzero(b)[0]); b=b*iv[b[q]]%5
        a=(l-l[q]*b)%5
        free=[j for j in range(7) if j not in (p,q)]
        r=(normals[:,:,free]-normals[:,:,p,None]*a[free]-normals[:,:,q,None]*b[free])%5
        raw=r@w5
        ok=(raw!=0).all(axis=1)
        # Discard nonsurjective matchings (conservative).
        N=int(ok.sum())
        scaled=((r[ok]*iv[value[ok],None])%5)@w5
        freq=np.bincount(scaled.ravel(),minlength=3125)[1:]
        top6=int(np.partition(freq,-6)[-6:].sum())
        # For each exceptional plane kernel permit every matching with that
        # kernel to fail, even if its actual target is not an exceptional hole.
        zz=np.sort(can5[raw[ok]],axis=1)
        counts=np.unique(3125*zz[:,0]+zz[:,1],return_counts=True)[1]
        for j,(lim,ex) in enumerate(zip(sizes,extra)):
            if n<lim:continue
            cap=top6+(int(np.sort(counts)[-ex:].sum()) if ex else 0)
            stats[j]['heavy flats']+=1
            stats[j]['not excluded']+=int(cap>=N)
            record=(N-cap,N,top6,n,X.tolist(),l.tolist(),m.tolist())
            if worst[j] is None or record[0]<worst[j][0]:worst[j]=record
for c,s,z in zip(profiles,stats,worst):
    print("four-tip full core orbits",len(cores),"caps",c,dict(s),
          "tightest (certified matching margin, surjective matchings, top-six bound,"
          " holes in flat, extra full sites, dual flat generators)",z,flush=True)
```
