```python
from itertools import product, combinations
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack

# For generic axes every chord-length function of a truncated cell is
# continuous piecewise affine. Its creases are contained in the projections
# of its edges. Enumerate arrangement vertices to separate the density LP:
# unlike a pixel-center test, this tests the actual continuous intercept plane.
def mesh(nt,n):
    s,i,j=np.array(list(product(range(nt),range(n),range(n)))).T
    a,b=s/nt,(s+1)/nt
    lo=s<nt//2
    X,V=np.where(lo,1-b,1.),np.where(lo,0.,-1.)
    Y,W=np.where(lo,0.,a),np.where(lo,1.,0.)
    vertices=np.array([np.stack([t,(X+V*t)*((i+di)/n-.5),(Y+W*t)*((j+dj)/n-.5)],axis=1)
                       for t,di,dj in product((a,b),(0,1),(0,1))]).transpose(1,0,2)
    eq=[];ub=[]
    for z,h in product(range(nt),range(n)):
        if z<nt//2:
            eq.append(((s==z)&(j==h))*(1-(z+1)/nt)/n)
            ub.append(((s==z)&(i==h))*((z+1)/nt)/n)
        else:
            eq.append(((s==z)&(i==h))*(z/nt)/n)
            ub.append(((s==z)&(j==h))*(1-z/nt)/n)
    return (a,b,i,j,X,V,Y,W,n),vertices,csr_matrix(eq),csr_matrix(ub)

def cross(a,b): return a[...,0]*b[...,1]-a[...,1]*b[...,0]
def arrangement(vertices,p,q):
    proj=vertices[:,:,1:]-vertices[:,:,:1]*np.array([p,q])
    es=set()
    for poly in np.round(proj,12):
        for i in range(8):
            for d in (1,2,4):
                if i&d:continue
                a,b=sorted((tuple(poly[i]),tuple(poly[i+d])))
                if a!=b:es.add((a,b))
    seg=np.array(sorted(es)); A=seg[:,0]; V=seg[:,1]-A
    pts=[A,A+V]
    for i,(a,v) in enumerate(zip(A,V)):
        sl=slice(i+1,None)
        D=cross(v,V[sl]); nz=np.abs(D)>1e-14
        ix=np.flatnonzero(nz)+i+1
        z=A[ix]-a
        t=cross(z,V[ix])/D[nz]
        u=cross(z,v)/D[nz]
        keep=(t>=-1e-9)&(t<=1+1e-9)&(u>=-1e-9)&(u<=1+1e-9)
        pts.append(a+t[keep,None]*v)
    return np.unique(np.round(np.vstack(pts),11),axis=0)

def chords(geo,p,q,points):
    a,b,i,j,X,V,Y,W,n=geo
    h=[((i/n-.5)*V-p,(i/n-.5)*X,0,-1),
       (p-((i+1)/n-.5)*V,-((i+1)/n-.5)*X,0,1),
       ((j/n-.5)*W-q,(j/n-.5)*Y,1,-1),
       (q-((j+1)/n-.5)*W,-((j+1)/n-.5)*Y,1,1)]
    assert all(min(abs(m))>1e-8 for m,*_ in h)
    out=[]
    for pts in np.array_split(points,1+len(points)*len(a)//150000):
        l=np.broadcast_to(a,(len(pts),len(a))).copy()
        r=np.broadcast_to(b,(len(pts),len(a))).copy()
        for m,c,d,f in h:
            w=(-c-f*pts[:,d,None])/m
            pos=m>0
            r[:,pos]=np.minimum(r[:,pos],w[:,pos])
            l[:,~pos]=np.maximum(l[:,~pos],w[:,~pos])
        out.append(csr_matrix(np.maximum(0,r-l)*np.sqrt(.5+p*p+q*q)))
    return vstack(out,format='csr')

def fit(nt,n,axes):
    geo,verts,eq,ub=mesh(nt,n)
    # With u,v retained, surrounding in the primary matching already implies
    # both other screens: their two fixed slopes are ±(1/2,-1/2), and
    # the sums of coordinates of the other slopes are 1/(p+q), 1/(p-q).
    det=[cross(np.array(axes[i]),np.array(axes[(i+1)%3])) for i in range(3)]
    assert min(det)>0 or max(det)<0
    M=[chords(geo,p,q,arrangement(verts,p,q)) for p,q in axes]
    starts=np.cumsum([0]+[m.shape[0] for m in M])
    A=vstack(M,format='csr');N=eq.shape[1]
    sel=set(np.linspace(0,A.shape[0]-1,min(250,A.shape[0]),dtype=int))
    E=hstack([eq,csr_matrix((eq.shape[0],1))]);U=hstack([ub,csr_matrix((ub.shape[0],1))])
    for it in range(75):
        ix=np.array(sorted(sel))
        r=linprog(np.r_[np.zeros(N),1.],
                  A_ub=vstack([U,hstack([A[ix],-np.ones((len(ix),1))])]),
                  b_ub=np.r_[np.ones(ub.shape[0]),np.zeros(len(ix))],A_eq=E,b_eq=np.ones(eq.shape[0]),
                  method='highs',options={'time_limit':15})
        if not r.success:return r.message
        vals=A@r.x[:-1]; top=vals.max()
        if top<.99999 or r.fun>1.00001 or top-r.fun<1e-7:
            return dict(iterations=it,vertices=starts[-1],rows=len(sel),
                        lower=r.fun,upper=top,support=int((r.x[:-1]>1e-8).sum()))
        for l,h in zip(starts,starts[1:]):
            idx=np.flatnonzero(vals[l:h]>r.fun+1e-8)+l
            if len(idx):
                sel.update(idx[np.argsort(-vals[idx])[:40]])
                sel.update(idx[np.linspace(0,len(idx)-1,min(30,len(idx)),dtype=int)])
    return ('unconverged',r.fun,top)

menus=[[(33/32,1/32),(-9/32,-33/32),(-33/32,17/32)],
       [(7/8,1/8),(-5/8,-3/8),(-5/8,3/8)],
       [(5/8,3/8),(-17/32,-15/32),(-17/32,15/32)]]
for nt,n in [(6,3),(8,4),(12,4),(12,5)]:
    for m,axes in enumerate(menus):
        print('mesh',nt,n,'menu',m,fit(nt,n,axes),flush=True)
```
