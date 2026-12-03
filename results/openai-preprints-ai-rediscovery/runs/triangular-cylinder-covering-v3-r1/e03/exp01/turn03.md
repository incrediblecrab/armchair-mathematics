```python
import itertools as it, math, time
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Standalone: the runner does not preserve temporary files across turns.
E=list(it.combinations(range(4),2))
P=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
D=10080
def centers(s):
    R=np.array([[1,0,0,0],[0,1,0,0],[0,0,1,0],[-1,-1,-1,s]])
    one=np.array([0,0,0,1])
    bounds=np.array([R[0],one-R[3],*(R[i+1]-R[i] for i in range(3))])
    cuts=np.array([2*(R[i]+R[j])-k*one for i,j in E for k in (1,2,3)])
    V=set()
    for a,b,c in it.combinations(np.vstack([bounds,cuts]),3):
        v=np.cross(b[:3],c[:3]); den=a[:3]@v
        if not den: continue
        num=-a[3]*v-b[3]*np.cross(c[:3],a[:3])-c[3]*np.cross(a[:3],b[:3])
        if den<0: den,num=-den,-num
        h=np.r_[num,den]
        if np.all(bounds@h>=0): V.add(tuple(h//math.gcd(*h)))
    parts=[np.array(sorted(V))]
    for cut in cuts:
        pieces=[]
        for W in parts:
            val=W@cut
            if min(val)<0<max(val): pieces.extend((W[val>=0],W[val<=0]))
            else: pieces.append(W)
        parts=pieces
    reps=[]
    for W in parts:
        x=R@(W/W[:,-1,None]).mean(axis=0)
        q=np.rint(x*D).astype(int); q[-1]=s*D-sum(q[:-1])
        h=np.r_[q[:3],D]
        assert np.all(bounds@h>0)
        assert np.all((cuts@h)*(cuts@np.r_[x[:3],1])>0)
        reps.extend(it.permutations(q))
    return np.array(reps)
FC=[None]+[centers(s) for s in (1,2,3)]

def geom(n):
    rows=[]
    for s in (1,2,3):
        for a,b,c in it.product(range(n-s+1),repeat=3):
            d=n-s-a-b-c
            if a<b or c<d or d<0: continue
            X=FC[s]+D*np.array([a,b,c,d])
            X=X[(X[:,0]>X[:,1])&(X[:,2]>X[:,3])]
            if len(X): rows.append(X)
    X=np.vstack(rows)
    def code(ax,i,j,k):
        return ((ax*(2*n+1)+i+n)*(2*n+1)+j+n)*8+k
    def edge(ax,u,v):
        i,f=np.divmod(u,D); j,g=np.divmod(v,D)
        return code(ax,i,j,2*((2*(f+g))//D)+(f>g))
    def mid(ax,u,v):
        i,f=np.divmod(u,D); j,g=np.divmod(v,D)
        return code(ax,i,j,2*(f>g)+(f+g>D))
    cols=[]
    for ax,(i,j) in enumerate(E):
        k,l=sorted(set(range(4))-{i,j})
        u,v=X[:,k],X[:,l]
        if ax in (0,5): cols.append(edge(ax,np.maximum(u,v),np.minimum(u,v)))
        else: cols.append(edge(1,u,v))
    for z,((i,j),(k,l)) in enumerate(P):
        u,v=X[:,i]-X[:,j],X[:,k]-X[:,l]
        if z==0: cols.append(mid(6,np.abs(u),np.abs(v)))
        else: cols.append(mid(7,np.maximum(u,v),np.minimum(u,v)))
    keys,idx=np.unique(np.stack(cols,axis=1),return_inverse=True)
    A=np.unique(np.sort(idx.reshape(-1,9),axis=1),axis=0)
    A=sparse.coo_matrix((np.ones(A.size),(np.repeat(np.arange(len(A)),9),A.ravel())),shape=(len(A),len(keys))).tocsr()
    ax=keys//(8*(2*n+1)**2)
    k=(keys%8)//2
    w=np.where((ax<6)&((k==1)|(k==2)),3,1)*np.where((ax==0)|(ax==5),2,4)
    assert np.array_equal(np.bincount(ax,weights=w),np.array([.5,2,0,0,0,.5,.5,1])*(16*n*n))
    return A,ax,w
def solve(g,lens,n):
    A,ax,w=g
    r=linprog(w/lens[ax],A_ub=-A,b_ub=-np.ones(A.shape[0]),bounds=(0,None),method="highs")
    assert r.success,r.message
    return r.fun/(4*n*n)
for n in [4,6,8,10]:
    start=time.monotonic()
    g=geom(n)
    print("n",n,"shape",g[0].shape,flush=True)
    for name,p,q in [("independent",1,1),("envelope",1,math.sqrt(.5)),
                     ("regular",math.sqrt(.5),math.sqrt(.5)),
                     ("mid75",math.sqrt(.75),.5),("mid90",math.sqrt(.9),math.sqrt(.1))]:
        print(name,round(solve(g,np.array([1]*6+[p,q,q]),n),10),flush=True)
    if n<=8:
        for a,b in [(.001,.001),(.05,.4),(.1,1),(.4,.7),(.6,.95)]:
            lens=np.sqrt([a,1,1,1,1,b,1-(a+b)/4,(a+b)/4,(a+b)/4])
            print((a,b),round(solve(g,lens,n),10),flush=True)
    print("seconds",round(time.monotonic()-start,1),flush=True)
```
