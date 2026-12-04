```python
from itertools import product
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack

# Include the exact edge slopes, not generic substitutes. On a facet
# parallel to the axis the chord may jump. At an arrangement vertex test
# all four one-sided limits; the only discontinuity lines are e_x=const
# or e_y=const. Evaluate the other (continuous) clipping terms at the vertex.
def mesh(nt,n):
    s,i,j=np.indices((nt,n,n)).reshape(3,-1)
    a,b=s/nt,(s+1)/nt
    X,V=np.where(s<nt//2,1-b,1.),np.where(s<nt//2,0.,-1.)
    Y,W=np.where(s<nt//2,0.,a),np.where(s<nt//2,1.,0.)
    ends=np.array([np.stack([t,(X+V*t)*((i+di)/n-.5),(Y+W*t)*((j+dj)/n-.5)],axis=1)
                   for t,di,dj in product((a,b),(0,1),(0,1))]).transpose(1,0,2)
    eq=[];ub=[]
    for z,h in product(range(nt),range(n)):
        if z<nt//2:
            eq.append(((s==z)&(j==h))*(1-(z+1)/nt)/n)
            ub.append(((s==z)&(i==h))*((z+1)/nt)/n)
        else:
            eq.append(((s==z)&(i==h))*(z/nt)/n)
            ub.append(((s==z)&(j==h))*(1-z/nt)/n)
    return ends,csr_matrix(eq),csr_matrix(ub)

def cross(a,b):return a[...,0]*b[...,1]-a[...,1]*b[...,0]
def arrangement(e):
    es=set()
    for poly in np.round(e,11):
        for i in range(8):
            for d in (1,2,4):
                if i&d:continue
                a,b=sorted((tuple(poly[i]),tuple(poly[i+d])))
                if a!=b:es.add((a,b))
    seg=np.array(sorted(es)); A=seg[:,0]; V=seg[:,1]-A
    pts=[A,A+V]
    for i,(a,v) in enumerate(zip(A,V)):
        sl=slice(i+1,None)
        D=cross(v,V[sl]); nz=np.abs(D)>1e-12
        ix=np.flatnonzero(nz)+i+1
        z=A[ix]-a
        t=cross(z,V[ix])/D[nz]
        u=cross(z,v)/D[nz]
        keep=(t>=-1e-8)&(t<=1+1e-8)&(u>=-1e-8)&(u<=1+1e-8)
        pts.append(a+t[keep,None]*v)
    return np.unique(np.round(np.vstack(pts),10),axis=0)

def matrix(ends,nt,axis):
    e=ends[:,:,1:] - ends[:,:,:1]*axis
    points=arrangement(e)
    forms=[]
    tangent=[[],[]]
    for d,sgn,k in [(0,1,0),(0,-1,2),(1,1,0),(1,-1,1)]:
        A=sgn*e[:,k,d]; m=sgn*e[:,k+4,d]-A
        tangent[d].extend((sgn*A[np.abs(m)<1e-10]).tolist())
        forms.append((d,sgn,A,m))
    dup=[]
    for d in (0,1):
        cs=np.unique(np.round(tangent[d],10))
        dup.append(np.any(np.abs(points[:,d,None]-cs)<2e-8,axis=1))
    blocks=[]
    for sx,sy in product((1,-1),repeat=2):
        ps=points[((sx==1)|dup[0])&((sy==1)|dup[1])]
        for pts in np.array_split(ps,1+len(ps)*len(e)//160000):
            if not len(pts):continue
            l=np.zeros((len(pts),len(e)));r=np.ones_like(l)
            for d,sgn,A,m in forms:
                h=sgn*pts[:,d,None]-A
                ix=m>1e-10;im=m< -1e-10;iz=~(ix|im)
                r[:,ix]=np.minimum(r[:,ix],h[:,ix]/m[ix])
                l[:,im]=np.maximum(l[:,im],h[:,im]/m[im])
                ok=h[:,iz] >= (-2e-8 if sgn*(sx,sy)[d]>0 else 2e-8)
                r[:,iz]=np.where(ok,r[:,iz],-1)
            M=np.maximum(r-l,0)
            M[M<2e-8]=0
            blocks.append(csr_matrix(M[M.max(axis=1)>0]))
    return vstack(blocks,format='csr')*(np.sqrt(.5+np.dot(axis,axis))/nt)

def fit(axes,eq,ub,limit):
    A=vstack(axes,format='csr');N=eq.shape[1];m=len(axes)
    S=np.cumsum([0]+[a.shape[0] for a in axes])
    sel=set(np.linspace(0,A.shape[0]-1,min(450,A.shape[0]),dtype=int))
    E=hstack([eq,csr_matrix((eq.shape[0],1))]);U=hstack([ub,csr_matrix((ub.shape[0],1))])
    for it in range(50):
        ix=np.array(sorted(sel))
        r=linprog(np.r_[np.zeros(N),1.],
                  A_ub=vstack([U,hstack([A[ix],-np.ones((len(ix),1))])]),
                  b_ub=np.r_[np.ones(ub.shape[0]),np.zeros(len(ix))],A_eq=E,b_eq=np.ones(eq.shape[0]),
                  method='highs',options={'time_limit':12})
        if not r.success:return r.message
        vals=A@r.x[:-1]; top=vals.max()
        if top<.999 or r.fun>1.00001 or top-r.fun<1e-6 or monotonic()>limit:
            return (round(r.fun,8),round(top,8),it,len(sel))
        for a,b in zip(S,S[1:]):
            vv=vals[a:b]
            idx=np.flatnonzero(vv>r.fun+1e-7)
            if len(idx):
                sel.update(a+idx[np.argsort(-vv[idx])[:65]])
                sel.update(a+idx[np.linspace(0,len(idx)-1,min(35,len(idx)),dtype=int)])
    return r.fun,top

start=monotonic()
for nt,n in [(12,4),(16,5),(24,5),(16,7)]:
    if monotonic()-start>175:break
    ends,E,U=mesh(nt,n)
    bc=[matrix(ends,nt,np.array(v)) for v in [(-.5,-.5),(-.5,.5)]]
    for eta in [3/8,1/8,1/32]:
        if monotonic()-start>230:break
        v=np.array([.5+eta,.5-eta])
        A=matrix(ends,nt,v)
        print("mesh",nt,n,"eta",eta,"one-sided rows",sum(m.shape[0] for m in [A,*bc]),
              "minimax lower/upper",fit([A,*bc],E,U,min(start+250,monotonic()+26)),
              "seconds",round(monotonic()-start,1),flush=True)
```
