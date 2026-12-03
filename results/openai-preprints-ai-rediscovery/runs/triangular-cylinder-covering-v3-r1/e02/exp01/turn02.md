```python
import numpy as np
from itertools import product, combinations
from scipy.stats import qmc
from math import sqrt, gcd
from functools import reduce
from time import monotonic

t0 = monotonic()
T = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],float)
E = np.array(list(combinations(range(4),2)))
def unit(x):
    return x/np.linalg.norm(x,axis=-1,keepdims=True)
def piece(h):
    h = np.asarray(h,float)
    ii,jj = E.T
    i,j = ii[h[ii]*h[jj]<0],jj[h[ii]*h[jj]<0]
    X = np.vstack([T[h<=0],(h[j,None]*T[i]-h[i,None]*T[j])/(h[j]-h[i])[:,None]])
    F = unit(np.vstack((T,h@T)))
    i,j = np.triu_indices(len(X),1)
    return X,F,i,j

def vals(P,N):
    X,F,i,j = P
    N = unit(np.atleast_2d(N))
    H = N@X.T
    S = np.sort(H,axis=1)
    L,R = S[:,:-1,None],S[:,1:,None]
    A,B = H[:,None,i],H[:,None,j]
    D = B-A
    good = (np.minimum(A,B)<=L)&(np.maximum(A,B)>=R)&(D!=0)
    D = np.where(D!=0,D,1.)
    # Use double cross product to avoid cancellation near facet normals.
    G = np.cross(N[:,None,:],np.cross(F[None,:,:],N[:,None,:]))
    g = np.linalg.norm(G,axis=-1)
    G /= np.maximum(g,1e-100)[:,:,None]
    V = X@G.transpose(0,2,1)
    def widths(t):
        # Clamp parameters before interpolation; non-crossing chords are discarded.
        C = V[:,None,i,:]+np.clip((t-A)/D,0,1)[:,:,:,None]*(V[:,None,j,:]-V[:,None,i,:])
        W = np.where(good[:,:,:,None],C,-10.).max(axis=2)-np.where(good[:,:,:,None],C,10.).min(axis=2)
        return np.where(g[:,None,:]>5e-14,W,10.)
    a,b = widths(L),widths(R)
    # Integrate each line on the interval where it realizes the lower envelope.
    u,v = a[:,:,:,None]-a[:,:,None,:],b[:,:,:,None]-b[:,:,None,:]
    u[abs(u)<2e-12] = 0.
    v[abs(v)<2e-12] = 0.
    t = np.divide(u,u-v,out=np.zeros_like(u),where=u!=v)
    lo = np.where((u>0)&(v<=0),t,0).max(axis=-1)
    hi = np.where((u<=0)&(v>0),t,1).min(axis=-1)
    later = np.arange(len(F))[:,None]>np.arange(len(F))[None,:]
    skip = ((u>0)&(v>0) | (u==0)&(v==0)&later).any(axis=-1)
    l = np.where(skip,0,np.maximum(hi-lo,0.))
    return (np.diff(S,axis=1)*(((2-hi-lo)*a+(hi+lo)*b)*l/2).sum(axis=-1)).sum(axis=-1)

for sign in [1,-1]:
    p=piece(sign*np.array([-7,-7,-3,1]))
    ns=np.array([[1,0,0],[1,1e-7,4e-7],[1,1e-4,4e-4],[0,1,0],[0,0,1]])
    print("diagnostic",sign,vals(p,ns)/sqrt(2))

def candidates(p,extra):
    X,F,ii,jj=p
    # True edges lie in two supporting planes. Include normals perpendicular
    # to pairs of edges, where two pairs of vertex heights tie.
    Y = X@F.T
    on = (abs(Y-Y.min(axis=0)) < 1e-11) | (abs(Y-Y.max(axis=0)) < 1e-11)
    S = abs(Y[ii]-Y[jj])<1e-11
    ok = (S & on[ii] & on[jj]).sum(axis=1)>=2
    edges = unit(X[ii[ok]]-X[jj[ok]])
    a,b = np.triu_indices(len(edges),1)
    cr = np.cross(edges[a],edges[b])
    return np.vstack((extra, F, cr[np.linalg.norm(cr,axis=1)>1e-10]))

I = np.array([n for n in product(range(-2,3),repeat=3)
    if any(n) and next(x for x in n if x)>0 and reduce(gcd,map(abs,n))==1],float)
z=(np.arange(64)+.5)/64
ang=np.arange(64)*np.pi*(3-sqrt(5))
N=unit(np.vstack((np.eye(3),I,np.c_[np.sqrt(1-z*z)*np.cos(ang),np.sqrt(1-z*z)*np.sin(ang),z])))
def local(p,n,initial=.11):
    v=vals(p,n)[0]
    n=unit(n)
    step=initial
    ang=np.arange(10)*np.pi/5
    for _ in range(50):
        e=unit(np.cross(n,np.eye(3)[np.argmin(abs(n))]))
        f=np.cross(n,e)
        dirs=unit(n+step*(np.cos(ang)[:,None]*e+np.sin(ang)[:,None]*f))
        vv=vals(p,dirs)
        k=vv.argmin()
        if vv[k]<v-1e-13:
            v,n=vv[k],dirs[k]
        else:
            step*=.45
            if step<2e-7:
                break
    return v,n

sam=qmc.Sobol(3,scramble=True,seed=73810).random_base2(10)
cuts=[]
for x,y,z in sam:
    # Vary log-ratio of the two extrema, the split of each pair, and cut type.
    b=2**(-7*x)
    cuts.append(np.array([-1,-y,b*z,b]))
    cuts.append(np.array([-1,-y,-z,b]))
    # Perturb the parallel-edge equality locus on a range of scales.
    cuts.append(np.array([-1,-y,b*(1-2**(-14*z)),b]))
for h in ([-7,-3,1,1],[-2,-2,1,1],[-1,-1,1,1],[-11,-7,-7,1],[-7,-7,-3,1]):
    cuts.append(np.array(h,float))

rows=[]
for h in cuts:
    bs=[]
    for s in (1,-1):
        p=piece(s*h)
        ns=candidates(p,N)
        vs=vals(p,ns)
        k=vs.argmin()
        bs.append((vs[k],unit(ns[k]),vs[:3].min()))
    r=sum(e[0] for e in bs)/sqrt(2)
    c=sum(e[2] for e in bs)/sqrt(2)
    rows.append((r,c,h,[e[1] for e in bs]))
def relative(row):
    r,c,_,_=row
    return (r-1)/(c-1) if c>1.0000001 else 2
pick=set(sorted(range(len(rows)),key=lambda i:rows[i][0])[:24])
pick.update(sorted(range(len(rows)),key=lambda i:relative(rows[i]))[:48])
pick.update(sorted(range(len(rows)),key=lambda i:rows[i][0]-rows[i][1])[:16])
pick.update(range(len(rows)-5,len(rows)))
out=[]
for i in pick:
    r,c,h,ns=rows[i]
    best=[local(piece(s*h),n) for s,n in zip((1,-1),ns)]
    out.append((sum(x[0] for x in best)/sqrt(2),c,h,[x[1] for x in best]))
print("cuts",len(cuts),"deficits grid/local",sum(r<.999999999 for r,*_ in rows),sum(r<.999999999 for r,*_ in out))
for title,results in [("best absolute",sorted(out,key=lambda r:r[0])[:5]),
                      ("best fraction of coordinate excess",sorted(out,key=relative)[:10])]:
    print(title)
    for r,c,h,ns in results:
        print("r %.12f c %.12f frac %.6f"%(r,c,relative((r,c,h,ns))),h.round(7),np.round(ns,6).tolist())
print("seconds",round(monotonic()-t0,2))
```
