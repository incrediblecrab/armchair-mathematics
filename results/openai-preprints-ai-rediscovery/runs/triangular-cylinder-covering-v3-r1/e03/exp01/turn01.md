```python
import tempfile, pathlib
work = pathlib.Path(tempfile.mkdtemp(prefix="simplex_tiles_"))
src = r'''
import itertools as it, math
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
E=list(it.combinations(range(4),2))
P=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
def fractional_centers(s):
    # Coordinates are (r0,r1,r2); r3=s-r0-r1-r2. Store forms as (normal,constant).
    R=np.array([[1,0,0,0],[0,1,0,0],[0,0,1,0],[-1,-1,-1,s]])
    one=np.array([0,0,0,1])
    bounds=np.array([R[0],one-R[3],*(R[i+1]-R[i] for i in range(3))])
    cuts=np.array([2*(R[i]+R[j])-k*one for i,j in E for k in (1,2,3)])
    forms=np.vstack([bounds,cuts])
    vertices=set()
    for a,b,c in it.combinations(forms,3):
        v=np.cross(b[:3],c[:3]); den=a[:3]@v
        if not den: continue
        num=-a[3]*v-b[3]*np.cross(c[:3],a[:3])-c[3]*np.cross(a[:3],b[:3])
        if den<0: den,num=-den,-num
        h=np.r_[num,den]
        if np.all(bounds@h>=0):
            vertices.add(tuple(h//math.gcd(*h)))
    V=np.array(sorted(vertices))
    parts=[V]
    for cut in cuts:
        pieces=[]
        for W in parts:
            val=W@cut
            if min(val)<0<max(val): pieces.extend((W[val>=0],W[val<=0]))
            else: pieces.append(W)
        parts=pieces
    centers=[R@(W/W[:,-1,None]).mean(axis=0) for W in parts]
    return np.array([x[list(p)] for x in centers for p in it.permutations(range(4))])
FC=[None]+[fractional_centers(s) for s in (1,2,3)]
def geom(n):
    rows=[]
    for s in (1,2,3):
        for a,b,c in it.product(range(n-s+1),repeat=3):
            d=n-s-a-b-c
            if d>=0: rows.append(FC[s]+[a,b,c,d])
    X=np.vstack(rows)
    def fl(x): return np.floor(x).astype('int32')
    def edgekey(ax,u,v):
        i,j=fl(u),fl(v)
        k=fl(2*(u-i+v-j))
        side=(u-i>v-j).astype(int)
        # 1/16 for outer small triangles on each side, 3/16 otherwise
        w=np.where((k==0)|(k==3),1,3)
        return np.stack(np.broadcast_arrays(ax,i,j,k,side,w),axis=-1)
    def midkey(ax,u,v):
        i,j=fl(u),fl(v)
        f,g=u-i,v-j
        k=(f>g).astype(int)*2+(f+g>1).astype(int)
        return np.stack(np.broadcast_arrays(ax,i,j,k,0,1),axis=-1)
    raw=[]; canon=[]
    for ax,(i,j) in enumerate(E):
        k,l=sorted(set(range(4))-{i,j})
        u,v=X[:,k],X[:,l]
        raw.append(edgekey(ax,u,v))
        if ax in (0,5):
            canon.append(edgekey(ax,np.maximum(u,v),np.minimum(u,v)))
        else:
            canon.append(edgekey(1,u,v))
    for z,((i,j),(k,l)) in enumerate(P):
        u,v=X[:,i]-X[:,j],X[:,k]-X[:,l]
        raw.append(midkey(6+z,u,v))
        if z==0: canon.append(midkey(6,np.abs(u),np.abs(v)))
        else: canon.append(midkey(7,np.maximum(u,v),np.minimum(u,v)))
    raw=np.stack(raw,axis=1).reshape(-1,6)
    canon=np.stack(canon,axis=1).reshape(-1,6)
    _,first=np.unique(raw,axis=0,return_index=True)
    keys,idx=np.unique(canon,axis=0,return_inverse=True)
    counts=np.bincount(idx[first],minlength=len(keys))
    A=np.unique(np.sort(idx.reshape(-1,9),axis=1),axis=0)
    A=sparse.coo_matrix((np.ones(A.size),(np.repeat(np.arange(len(A)),9),A.ravel())),shape=(len(A),len(keys))).tocsr()
    # Coefficients in units 1/(16*n*n), before division by transformed length.
    w=keys[:,-1]*counts/(16*n*n)
    return A,keys,w
def lengths(a,b):
    # a,b are squared lengths.
    return np.sqrt([a,1,1,1,1,b,1-(a+b)/4,(a+b)/4,(a+b)/4])
def solve(g,a,b):
    A,keys,w=g
    cost=w/lengths(a,b)[keys[:,0]]
    r=linprog(cost,A_ub=-A,b_ub=-np.ones(A.shape[0]),bounds=(0,None),method='highs')
    assert r.success,r.message
    return 4*r.fun,r.x
'''
(work/'tiles.py').write_text(src)
exec(src)
print("work",work,"fraction pattern counts",list(map(len,FC[1:])))
g=geom(4)
print("model",g[0].shape,"total unscaled coefficients by orbit axis",np.bincount(g[1][:,0],weights=g[2]))
for a,b in [(1,1),(.85,1),(.6,1),(.3,1),(.05,1),(.7,.7),(.4,.4),(.05,.4),(.1,.1),(.01,.01)]:
    v,x=solve(g,a,b)
    print(a,b,round(v,10),np.count_nonzero(x>1e-8))
```
