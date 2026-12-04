```python
from fractions import Fraction as F
from itertools import product
from math import lcm, sqrt
from time import monotonic
from base64 import b85encode
from zlib import compress
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, coo_matrix, hstack, vstack
from scipy.sparse.csgraph import maximum_flow

# Let each frozen-width bin travel with its own center, rather than losing all
# the unused width at the two outer faces. A convex interpolation of the two
# placements preserves disjointness and both horizontal marginal constraints.
Q=2**17
def geometry(nt,n,spread):
    s,i,j=np.indices((nt,n,n)).reshape(3,-1)
    h=np.where(s<nt//2,nt-1-s,s)
    E=[];U=[]
    for z,b in product(range(nt),range(n)):
        lo=z<nt//2
        E.append(((s==z)&((j if lo else i)==b)).astype(float))
        U.append(((s==z)&((i if lo else j)==b)).astype(float))
    # Variables are conditional probabilities, with active marginal sum 1.
    cap=np.repeat(np.array([max(nt-z-1,z)/min(z+1,nt-z)
                            if z<nt//2 else z/(nt-z) for z in range(nt)]),n)
    return (s,i,j,h,nt,n,spread),csr_matrix(E),csr_matrix(U),cap

def cross(a,b):return a[...,0]*b[...,1]-a[...,1]*b[...,0]
def arrangement(e):
    seg=set()
    for c in e.tolist():
        for k in range(8):
            for d in (1,2,4):
                if not k&d:
                    a,b=sorted((tuple(c[k]),tuple(c[k+d])))
                    if a!=b:seg.add((a,b))
    seg=np.array(sorted(seg),np.int64);A=seg[:,0]; V=seg[:,1]-A
    pts=[np.c_[a,np.ones(len(a),np.int64)] for a in (A,A+V)]
    for k,(a,v) in enumerate(zip(A,V)):
        w=V[k+1:];D=cross(v,w);ix=np.flatnonzero(D)
        z=A[k+1:][ix]-a
        t=cross(z,w[ix])*np.sign(D[ix]);u=cross(z,v)*np.sign(D[ix]);D=abs(D[ix])
        good=(t>=0)&(t<=D)&(u>=0)&(u<=D)
        D=D[good];t=t[good]
        P=np.c_[D[:,None]*a+t[:,None]*v,D]
        pts.append(P//np.gcd.reduce(abs(P),axis=1)[:,None])
    return np.unique(np.vstack(pts),axis=0)

def chart(geo,p,q):
    s,i,j,h,nt,n,spread=geo
    D=lcm(2*nt*n*spread.denominator,nt*p.denominator,nt*q.denominator)
    u=D//(2*nt*n);v=int(u*spread)
    e=[]
    for dt,di,dj in product(range(2),repeat=3):
        t=s+dt
        X=np.where(s<nt//2,h,nt-t);Y=np.where(s<nt//2,t,h)
        x=X*(2*(i+di)-n)*u+(nt-t-X)*(2*i+1-n)*v
        y=Y*(2*(j+dj)-n)*u+(t-Y)*(2*j+1-n)*v
        e.append(np.stack((x-t*int(p*D/nt),y-t*int(q*D/nt)),axis=1))
    e=np.stack(e,axis=1);pts=arrangement(e)
    forms=[]
    for coord,sign,k in ((0,1,0),(0,-1,2),(1,1,0),(1,-1,1)):
        base=e[:,k,coord]; m=sign*(e[:,k+4,coord]-base)
        forms.append((coord,sign,base,m))
    # Include every closed cell. Even for a tangent axis this gives a valid
    # upper bound. Discontinuities can only increase the value on their face.
    assert Q*(abs(pts[:,:2]).max()+pts[:,2].max()*abs(e).max())<2**62
    out=[]
    for P in np.array_split(pts,1+len(pts)*len(e)//180000):
        l=np.zeros((len(P),len(e)),np.int64);r=np.full_like(l,Q)
        Z=P[:,2,None]
        for d,f,base,m in forms:
            b=f*(P[:,d,None]-Z*base)
            ip=m>0; im=m<0; iz=m==0
            r[:,ip]=np.minimum(r[:,ip],-((-Q*b[:,ip])//(Z*m[ip])))
            l[:,im]=np.maximum(l[:,im],(Q*b[:,im])//(Z*m[im]))
            r[:,iz]=np.where(b[:,iz]>=0,r[:,iz],-1)
        M=np.maximum(r-l,0)
        out.append(csr_matrix(M[M.max(axis=1)>0].astype(np.int32)))
    return vstack(out,format='csr'),F(1,2)+p*p+q*q

def rounding(x,geo):
    s,i,j,h,nt,n,_=geo
    den=65536
    B=[]
    for z,b in enumerate(x.reshape(nt,n,n)):
        h0=int(h[z*n*n]);small=nt-h0
        T=np.floor(np.maximum(0,(b if z<nt//2 else b.T))*den).astype(np.int64)
        deficit=den-T.sum(axis=0);slack=h0*den//small-T.sum(axis=1)
        if min(deficit)<0 or min(slack)<0:return None
        src=2*n;dst=src+1
        rows=[src]*n;cols=list(range(n));vals=deficit.tolist()
        for col,row in product(range(n),repeat=2):
            rows.append(col);cols.append(n+row);vals.append(n)
        rows+=list(range(n,2*n));cols +=[dst]*n;vals+=np.minimum(slack,n*n).tolist()
        G=coo_matrix((np.array(vals,np.int64),(rows,cols)),shape=(dst+1,dst+1)).tocsr()
        f=maximum_flow(G,src,dst)
        if f.flow_value!=sum(deficit):return None
        T+=f.flow[:n,n:2*n].toarray().T
        assert np.all(T.sum(axis=0)==den) and T.sum(axis=1).max()*small<=h0*den
        B.append(T if z<nt//2 else T.T)
    return np.stack(B).ravel(),den

def fit(geo,E,U,cap,mats,stop):
    s,i,j,h,nt,n,_=geo
    A=vstack([m.astype(float).multiply(n/(Q*h)*sqrt(float(v))) for m,v in mats],format='csr')
    starts=np.cumsum([0]+[m.shape[0] for m,_ in mats]);N=len(s)
    sel=np.linspace(0,A.shape[0]-1,min(450,A.shape[0]),dtype=int)
    EE=hstack([E,csr_matrix((E.shape[0],1))]);UU=hstack([U,csr_matrix((U.shape[0],1))])
    rng=np.random.default_rng(42)
    for it in range(35):
        if monotonic()>stop:return ('timeout',it)
        r=linprog(np.r_[np.zeros(N),1.],
                  A_ub=vstack([UU,hstack([A[sel],-np.ones((len(sel),1))])]),
                  b_ub=np.r_[cap,np.zeros(len(sel))],A_eq=EE,b_eq=np.ones(E.shape[0]),
                  method='highs-ipm',options={'time_limit':max(2,stop-monotonic())})
        if not r.success:return r.message
        vals=A@r.x[:-1]; top=vals.max()
        if top<1:
            rr=rounding(r.x[:-1],geo)
            if rr is not None:
                b,den=rr
                # Upward-round the exact physical densities to a common denominator.
                R=2**20
                d=-((-R*nt*n*b)//(den*h))
                assert int(d.max())*len(d)*Q<2**62
                bound=[v*F(int((m@d).max()),Q*nt*R)**2 for m,v in mats]
                if max(bound)<1:
                    return ('CERT',it,[str(z) for z in bound],
                            b85encode(compress(b.astype('<u4').tobytes(),9)).decode())
        if r.fun>1.00001:return ('insufficient',it,round(r.fun,8))
        new=[]
        for a,b in zip(starts,starts[1:]):
            vv=vals[a:b]
            idx=np.flatnonzero(vv>r.fun+1e-7)
            if len(idx):
                new.extend(a+idx[np.argsort(-vv[idx])[:65]])
                new.extend(a+rng.choice(idx,min(55,len(idx)),replace=False))
        sel=np.unique(np.r_[sel[vals[sel]>r.fun-.015],np.array(new,dtype=int)])
    return ('limit',r.fun,top)

start=monotonic();found=set();half=F(1,2)
for nt,n,spread,etas in [(12,5,F(1),[F(1,8),F(3,8),F(1,32)]),
                         (16,6,F(1),[F(1,8),F(1,32)]),
                         (16,7,F(1),[F(1,8),F(1,32)]),
                         (16,7,F(0),[F(1,8),F(3,8)]),
                         (20,7,F(1),[F(1,8),F(1,32)])]:
    if monotonic()-start>235:break
    geo,E,U,cap=geometry(nt,n,spread)
    bc=[chart(geo,-half,-half),chart(geo,-half,half)]
    for eta in etas:
        if eta in found or monotonic()-start>245:continue
        axis=chart(geo,half+eta,half-eta)
        ans=fit(geo,E,U,cap,[axis,*bc],min(start+260,monotonic()+47))
        print("mesh",nt,n,"spread",spread,"eta",eta,
              "result",ans[:3] if isinstance(ans,tuple) else ans,flush=True)
        if ans[0]=='CERT':
            found.add(eta)
            print("density probability numerators /65536, little-endian uint32 zlib/base85:",
                  ans[3],flush=True)
```
