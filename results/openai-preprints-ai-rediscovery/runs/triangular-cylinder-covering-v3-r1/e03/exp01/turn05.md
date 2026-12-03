```python
import itertools as it, math, time
from functools import lru_cache
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Use every direction that is an intersection of two distinct mesh-plane
# orientations: 6 edges, 3 opposite midpoints, 12 face medians, 4 altitudes.
# No additional 3D arrangement cuts are needed.
S4=list(it.permutations(range(4)))
H=[g for g in S4 if set(g[:2])=={0,1}]
E=list(it.combinations(range(4),2))
D=48
F={}
for s,expected in [(1,2),(2,4),(3,2)]:
    reps={}
    for q in it.combinations(range(1,D),4):
        if sum(q)!=s*D: continue
        t=[2*(q[i]+q[j]) for i,j in E]
        if any(z%D==0 for z in t): continue
        reps[tuple(z//D for z in t)]=q
    # Counts independently obtained by vertex enumeration in turn 3.
    assert len(reps)==expected
    F[s]=np.array([p for q in reps.values() for p in it.permutations(q)])

def centers(n,G):
    parts=[]
    for s in (1,2,3):
        for a,b,c in it.product(range(n-s+1),repeat=3):
            d=n-s-a-b-c
            if min(d,a-b,c-d)<0 or (G is S4 and b<c): continue
            X=F[s]+D*np.array([a,b,c,d])
            ok=(X[:,0]>X[:,1])&(X[:,2]>X[:,3])
            if G is S4: ok &= X[:,1]>X[:,2]
            if ok.any(): parts.append(X[ok])
    return np.vstack(parts)

types=[(1,-1,0,0),(1,1,-1,-1),(-2,1,1,0),(-3,1,1,1)]
def axis(typ,g):
    v=[0]*4
    for i,c in zip(g,types[typ]): v[i]=c
    return min(tuple(v),tuple(-z for z in v))

def key(typ,X,g,n):
    a,b,c,d=[X[:,i] for i in g]
    if typ==0: u,v=c,d
    elif typ==1: u,v=a-b,c-d
    elif typ==2: u,v=d,b-c
    else: u,v=b-c,c-d
    i,f=np.divmod(u,D); j,h=np.divmod(v,D)
    if typ==0: k=2*(2*(f+h)//D)+(f>h)
    elif typ==1: k=2*(f>h)+(f+h>D)
    elif typ==2: k=0
    else: k=(f+h>D).astype(int)
    return ((i+n)*(2*n+1)+j+n)*8+k

@lru_cache(None)
def weight(typ,idx,n):
    i,j=divmod(idx//8,2*n+1); i-=n; j-=n; k=idx%8
    if typ==0: return 3 if k//2 in (0,3) else 9
    if typ==1: return 3
    # Exact area in projection coordinates, clipped to the actual shadow.
    # Work in doubled coordinates; all clip intersections are half-integral.
    p=(2*i,2*j); q=(2*i+2,2*j); r=(2*i+2,2*j+2); s=(2*i,2*j+2)
    if typ==2:
        poly=[p,q,r,s]; planes=[(1,1),(1,-1)]
    else:
        poly=[q,r,s] if k else [p,q,s]
        planes=[(-2,-1),(1,-1),(1,2)]
    for a,b in planes:
        new=[]
        for x,y in zip(poly,poly[1:]+poly[:1]):
            h=2*n-a*x[0]-b*x[1]; jh=2*n-a*y[0]-b*y[1]
            if h>=0: new.append(x)
            if h*jh<0:
                v=[h*y[i]-jh*x[i] for i in (0,1)]
                assert all(z%(h-jh)==0 for z in v)
                new.append(tuple(z//(h-jh) for z in v))
        poly=new
    twice=abs(sum(x[0]*y[1]-x[1]*y[0] for x,y in zip(poly,poly[1:]+poly[:1])))
    # Projection Jacobians for unit barycentric parameter:
    # 1/2 for a median, 1/3 for an altitude. Unit of weight: 1/(48*n²).
    return twice*(3 if typ==2 else 2)

def model(n,G):
    X=centers(n,G)
    columns=[]; weights=[]; vectors=[]; orbittypes=[]
    for typ,den in enumerate([1,2,2,3]):
        seen=set()
        for t in S4:
            if axis(typ,t) in seen: continue
            group={}
            for h in G:
                g=tuple(h[i] for i in t)
                group.setdefault(axis(typ,g),[]).append(g)
            seen.update(group)
            pairs=[]; entries=[]
            for gs in group.values():
                keys=np.stack([key(typ,X,g,n) for g in gs])
                can=keys.min(axis=0)
                entries.append(can)
                for k in keys:
                    pairs.append(np.unique(k*100000+can))
            both=np.unique(np.concatenate(pairs))
            raw,canon=np.divmod(both,100000)
            assert len(np.unique(raw))==len(raw)
            labels,ix=np.unique(canon,return_inverse=True)
            w=np.bincount(ix,weights=[weight(typ,int(k),n) for k in raw])*len(group)
            assert np.all(w>0) and sum(w)==24*n*n*len(group),(typ,t,sum(w))
            start=len(weights)
            columns.extend([start+np.searchsorted(labels,k) for k in entries])
            weights.extend(w)
            vectors.extend([np.array(axis(typ,t))/den]*len(w))
            orbittypes.extend([typ]*len(w))
    inc=np.unique(np.sort(np.stack(columns,axis=1),axis=1),axis=0)
    assert inc.shape[1]==25
    A=sparse.coo_matrix((np.ones(inc.size),(np.repeat(np.arange(len(inc)),25),inc.ravel())),
                        shape=(len(inc),len(weights))).tocsr()
    return A,np.array(weights),np.array(vectors),np.array(orbittypes)

def solve(g,n,a,b,subset=None):
    A,w,v,typ=g
    sq=np.array([a,1,1,1,1,b])
    lens=np.sqrt(-sum(d*v[:,i]*v[:,j] for (i,j),d in zip(E,sq)))
    r=linprog(w/lens,A_ub=-A,b_ub=-np.ones(A.shape[0]),
              bounds=(0,None) if subset is None else [(0,None if t in subset else 0) for t in typ],
              method='highs')
    assert r.success,r.message
    return round(r.fun/(12*n*n),10),np.round(np.bincount(typ,weights=r.x*w/lens)/(12*n*n),6)

start=time.monotonic()
for n in (4,6,8,10,12,16):
    g=model(n,S4)
    print("regular",n,g[0].shape,solve(g,n,1,1),"sec",round(time.monotonic()-start,1),flush=True)
for n in (6,8,10):
    g=model(n,H)
    print("four-cross-edge family",n,g[0].shape,flush=True)
    for a,b in [(1,.95),(1,.5),(1,.05),(.5,.5),(.05,.4),(.05,.05)]:
        print(a,b,solve(g,n,a,b),"sec",round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>240: break
    if time.monotonic()-start>240: break
```
