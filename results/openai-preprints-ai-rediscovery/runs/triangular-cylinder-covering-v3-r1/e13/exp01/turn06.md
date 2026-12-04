```python
from itertools import combinations
from functools import lru_cache
from time import monotonic
import numpy as np
from scipy.spatial import ConvexHull

# Use fibers between knots on opposite edges. For edge intervals I,J the
# block conv(P_I,Q_J) is a tetrahedron, and these blocks tile the body.
# Choose one independent rational interface height h_ij on each knot fiber.
# In each block take the lower hull of its two P endpoints and its four
# interface points, and the upper hull with the two Q endpoints. These
# two hulls cover: their union covers every boundary triangle (the two
# interface points on that triangle cut off its apex); cone the boundary
# to any point of their common interface hull. Thus no planarity assumption
# on the four interface points, or compatibility assumption on diagonals,
# is needed. The fixed middle plane can be overlaid without losing any cover.
def fiber_mesh(a,b,H,D=16):
    L=D**2
    P=[(L,int(v),int(v)) for v in (2*np.asarray(a)-D)*D]
    Q=[(-L,int(v),int(-v)) for v in (2*np.asarray(b)-D)*D]
    V=P+Q
    K=np.empty(H.shape,dtype=int)
    for i,p in enumerate(P):
        for j,q in enumerate(Q):
            h=int(H[i,j]); K[i,j]=len(V)
            V.append(tuple(((D-h)*x+h*y)//D for x,y in zip(p,q)))
    m,n=len(a)-1,len(b)-1
    lower=[]; upper=[]
    for i in range(m):
        for j in range(n):
            ids=set(K[i:i+2,j:j+2].ravel().tolist())
            lower.append(ids|{i,i+1})
            upper.append(ids|{len(P)+j,len(P)+j+1})
    return np.array(V,dtype=np.int64),lower,upper

# All numbers in the normal and brightness arrays are integers. The final
# divisions, sqrt, and ordering here are for screening, not certificates.
def pcost(V,ids):
    X=V[sorted(ids)]
    tr=X[ConvexHull(X).simplices]
    N=np.cross(tr[:,1]-tr[:,0],tr[:,2]-tr[:,0])
    g=np.gcd.reduce(abs(N),axis=1)
    N=N[g>0]; g=g[g>0]
    N//=g[:,None]
    N*=np.sign(N[np.arange(len(N)),(N!=0).argmax(axis=1)])[:,None]
    N,inv=np.unique(N,axis=0,return_inverse=True)
    wt=np.zeros(len(N),dtype=np.int64); np.add.at(wt,inv,g)
    ix,jx=np.triu_indices(len(N),1)
    ds=np.cross(N[ix],N[jx])
    ds//=np.gcd.reduce(abs(ds),axis=1)[:,None]
    br=wt@abs(N@ds.T)
    # Regular sign tetra: facet twice-area vectors are 4*L^2 times
    # its four sign vectors (up to sign). Its minimum shadow is 2sqrt(2)L^2.
    L=int(V[0,0])
    sig=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])
    aff=br/(4*L**2*abs(sig@ds.T).sum(axis=0))
    eu=br/(8*np.sqrt(2)*L**2*np.linalg.norm(ds.astype(float),axis=1))
    return np.array([aff.min(),eu.min()])

def stripcost(V,lo,up,m,n):
    # Optimize all subdivisions into contiguous low rows and high columns;
    # all these subdivisions achieve 1/2 at the planar middle interface.
    cache={}
    def pr(ids):
        key=tuple(sorted(ids))
        if key not in cache: cache[key]=pcost(V,key)
        return cache[key]
    def sweep(groups):
        opt=[np.zeros(2)]
        for k in range(1,len(groups)+1):
            opts=[]; ids=set()
            for l in range(k-1,-1,-1):
                ids.update(groups[l])
                opts.append(opt[l]+pr(ids))
            opt.append(np.min(opts,axis=0))
        return opt[-1]
    return (sweep([set.union(*(lo[i*n+j] for i in range(m))) for j in range(n)])+
            sweep([set.union(*(up[i*n+j] for j in range(n))) for i in range(m)]))

@lru_cache(None)
def parts(s):
    if not s: return [()]
    a=s; out=[]
    while a:
        if a&(s&-s):
            out.extend((a,)+p for p in parts(s^a))
        a=(a-1)&s
    return out

p8=np.array([p+(0,)*(8-len(p)) for p in parts(255)])
def all8(V,C):
    sets=[frozenset() for _ in range(256)]
    costs=np.zeros((256,2)); cache={}
    for s in range(1,256):
        b=s&-s; sets[s]=sets[s^b]|C[b.bit_length()-1]
        k=sets[s]
        if k not in cache: cache[k]=pcost(V,k)
        costs[s]=cache[k]
    vals=costs[p8].sum(axis=1)
    j=vals.argmin(axis=0)
    return vals[j,[0,1]],p8[j[0]][p8[j[0]]!=0].tolist()

rng=np.random.default_rng(625171)
tic=monotonic(); stats={}; best={}; best8=None; nhit=0; D=16
def record(tag,v,desc):
    stats[tag]=stats.get(tag,0)+1
    if tag not in best or v[0]<best[tag][0][0]-1e-12: best[tag]=(v.tolist(),desc)
for k in range(2400):
    m,n=[(2,2),(2,3),(3,3),(3,4),(4,4)][k%5]
    a=[0,*sorted(rng.choice(np.arange(1,D),m-1,replace=False).tolist()),D]
    b=[0,*sorted(rng.choice(np.arange(1,D),n-1,replace=False).tolist()),D]
    typ=(k//5)%6
    if k==0: H=np.full((m+1,n+1),8); typ=-1
    elif typ==0:
        H=np.full((m+1,n+1),8)
        H[rng.integers(m+1),rng.integers(n+1)]+=rng.choice([-3,-1,1,3])
    elif typ==1: H=8+rng.integers(-1,2,(m+1,n+1))
    elif typ==2:
        H=8+np.outer(rng.choice([-1,1],m+1),rng.choice([-1,1],n+1))*rng.integers(1,6)
    elif typ==3: H=8+rng.integers(-4,5,(m+1,1))+rng.integers(-3,4,(1,n+1))
    elif typ==4: H=rng.integers(1,16,(m+1,n+1))
    else:
        H=np.full((m+1,n+1),8); H[1:-1,1:-1]=rng.integers(1,16,(m-1,n-1))
    V,lo,up=fiber_mesh(a,b,H)
    ans=stripcost(V,lo,up,m,n)
    desc=(k,a,b,H.tolist())
    record(typ,ans,desc)
    if ans[0]<.5-1e-9:
        nhit+=1
        if nhit<=3: print("strip affine candidate",ans,desc,flush=True)
    if m==n==2 and (k<480 or ans[0]<.5-1e-9):
        val,part=all8(V,lo+up)
        if k==0: print("baseline all-eight",val,part,flush=True)
        if np.ptp(H)>0 and (best8 is None or val[0]<best8[0][0]-1e-12):
            best8=(val.tolist(),part,desc)
        if val[0]<.5-1e-9:
            print("crossing affine candidate",val,part,desc,flush=True)
            if val[1]<.5-1e-9: break
    if monotonic()-tic>175: break
print("strip counts",stats,"strict affine screens",nhit)
for tag in sorted(best): print("lowest strip affine for type",tag,best[tag])
print("lowest warped eight-cell affine",best8,"seconds",round(monotonic()-tic,2))
```
