```python
from fractions import Fraction as F
from itertools import product
from math import lcm, sqrt, isqrt
from time import monotonic
from base64 import b85encode
from zlib import compress
import numpy as np
from scipy.optimize import minimize
from scipy.sparse import csr_matrix, coo_matrix, vstack
from scipy.sparse.csgraph import maximum_flow

# Seek a reproducible density, not just its hash. Optimize distance to the
# feasible halfspaces simultaneously, keeping the forced marginals affine.
# Only integer verification below can declare a success.
nt,n,Q = 16,7,2**17
s,i,j=np.indices((nt,n,n)).reshape(3,-1)
h=np.maximum(s,nt-1-s)
N=len(s)
perm=np.arange(N).reshape(nt,n,n).copy()
perm[nt//2:]=perm[nt//2:].transpose(0,2,1).copy()
perm=perm.ravel()
hc=h.reshape(nt,n,n)[:,0,0]
cap=hc/(nt-hc)
mid=hc*2==nt

def cross(a,b): return a[...,0]*b[...,1]-a[...,1]*b[...,0]
def vertices(e):
    seg=set()
    for c in e.tolist():
        for k in range(8):
            for d in (1,2,4):
                if not k&d:
                    a,b=sorted((tuple(c[k]),tuple(c[k+d])))
                    if a!=b: seg.add((a,b))
    seg=np.array(sorted(seg),np.int64); A=seg[:,0]; V=seg[:,1]-A
    assert int(np.abs(e).max()+1)**3*64<2**62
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

def chart(p,q):
    D=lcm(2*nt*n,nt*p.denominator,nt*q.denominator)
    u=D//(2*nt*n);e=[]
    for dt,di,dj in product(range(2),repeat=3):
        t=s+dt
        X=np.where(s<nt//2,h,nt-t);Y=np.where(s<nt//2,t,h)
        e.append(np.stack((X*(2*(i+di)-n)*u-t*int(p*D/nt),
                           Y*(2*(j+dj)-n)*u-t*int(q*D/nt)),axis=1))
    e=np.stack(e,axis=1);P=vertices(e)
    forms=[]; tangent=[set(),set()]; gaps=[]
    for d,sign,k in ((0,1,0),(0,-1,2),(1,1,0),(1,-1,1)):
        base=e[:,k,d]; m=sign*(e[:,k+4,d]-base)
        if np.any(m==0): tangent[d].add(sign)
        gaps.append(F(int(min(abs(m[m!=0])))*nt,D))
        forms.append((d,sign,base,m))
    assert all(len(signs)<=1 for signs in tangent)
    assert Q*(int(abs(P[:,:2]).max())+int(P[:,2].max())*int(abs(e).max()))<2**62
    out=[]
    for ps in np.array_split(P,1+len(P)*N//160000):
        z=ps[:,2,None]
        l=np.zeros((len(ps),N),np.int64);r=np.full_like(l,Q)
        for d,f,base,m in forms:
            b=f*(ps[:,d,None]-z*base)
            ip=m>0;im=m<0;iz=m==0
            r[:,ip]=np.minimum(r[:,ip],-((-Q*b[:,ip])//(z*m[ip])))
            l[:,im]=np.maximum(l[:,im],(Q*b[:,im])//(z*m[im]))
            r[:,iz]=np.where(b[:,iz]>=0,r[:,iz],-1)
        M=np.maximum(r-l,0)
        out.append(csr_matrix(M[M.max(axis=1)>0][:,perm].astype(np.int32)))
    return vstack(out,format='csr'),F(1,2)+p*p+q*q,min(gaps)

def tangent(x):
    y=x.reshape(nt,n,n).copy()
    y-=y.mean(axis=1,keepdims=True)
    y[mid]-=y[mid].mean(axis=2,keepdims=True)
    return y

def repair(b,D):
    # The answer is a nonnegative integer transportation table, not a
    # floating approximation to marginal equalities. Scale by D afterwards.
    out=[]
    for z,bz in enumerate(b):
        for wig in (1,2,4,8,16,32,64,128,256,512,1024,2048):
            L=np.maximum(0,np.floor(D*bz-wig)).astype(int)
            U=np.minimum(D,np.ceil(D*bz+wig)).astype(int)
            dc=D-L.sum(axis=0); sr=int(hc[z])*D//int(nt-hc[z])-L.sum(axis=1)
            if np.min(dc)<0 or np.min(sr)<0 or np.min(U-L)<0:continue
            R=[2*n]*n; C=list(range(n)); V=dc.tolist()
            for a,b0 in product(range(n),repeat=2):
                R.append(a); C.append(n+b0); V.append(U[b0,a]-L[b0,a])
            R+=list(range(n,2*n));C+=[2*n+1]*n; V+=sr.tolist()
            G=coo_matrix((np.array(V,np.int64),(R,C)),shape=(2*n+2,2*n+2)).tocsr()
            flow=maximum_flow(G,2*n,2*n+1)
            if flow.flow_value!=sum(dc): continue
            B=L+flow.flow[:n,n:2*n].toarray().T
            assert np.all(B.sum(axis=0)==D) and min(B.flat)>=0
            assert max(B.sum(axis=1))*int(nt-hc[z])<=D*int(hc[z])
            out.append(B);break
        else:return None
    return np.stack(out).ravel()

def up_sqrt(v):
    D=2**30
    a=v*D**2;b=isqrt(a.numerator//a.denominator)
    return F(b+int(b*b<a),D)

def certify(b,mats):
    for D in (256,1024,4096,65536):
        Z=repair(b,D)
        if Z is None:continue
        R=2**20
        dens=-((-R*nt*n*Z)//(D*h[perm]))
        assert int(dens.max())*N*Q<2**62
        sq=[v*F(int((m@dens).max()),Q*nt*R)**2 for m,v,g in mats]
        if max(sq)>=1:continue
        # Perturb each slope coordinate by <= delta. Match the intercept at
        # t=1/2 and shift each nominal coordinate by delta/2 towards the
        # inside of its tangent walls (all of one sign). Every nontangent
        # endpoint of a time interval moves by <=delta/g. Hence each chord's
        # time increases by <=2*delta/g. New speed <=2 and <=(1+3*delta)
        # times nominal speed. This bound also works for newly nonempty chords.
        k=4
        while True:
            d=F(1,2**k)
            if all((1+3*d)*up_sqrt(v)+4*d*F(int(dens.sum()),R)/g<1
                   for v,(_,_,g) in zip(sq,mats)):break
            k+=1
        orig=np.empty_like(Z);orig[perm]=Z
        typ='<u2' if max(orig)<65536 else '<u4'
        print("CERT probability denominator",D,"dtype",typ,"squared line bounds",
              list(map(str,sq)),"independent slope-box radius",str(d),flush=True)
        print("original order (slab,xbin,ybin), zlib/base85:",
              b85encode(compress(orig.astype(typ).tobytes(),9)).decode(),flush=True)
        return True
    return False

class Found(Exception):pass
class Expired(Exception):pass
def seek(mats,targets,stop,initial):
    A=vstack([m.astype(float).multiply(n/(Q*h[perm])*sqrt(float(v)))
              for m,v,g in mats],format='csr')
    AT=A.T.tocsr()
    best=(np.inf,initial.copy());ncalls=0
    x=initial.copy()
    for target in targets:
        def fun(x):
            nonlocal ncalls,best
            if monotonic()>stop:raise Expired
            b=tangent(x)+1/n
            vals=A@b.ravel()
            vio=np.maximum(vals-target,0)
            neg=np.minimum(b,0)
            exc=np.maximum(b.sum(axis=2)-cap[:,None],0)
            grad=(AT@vio).reshape(nt,n,n)+8*neg+4*exc[:,:,None]
            loss=(vio@vio+8*np.sum(neg**2)+4*np.sum(exc**2))/2
            score=max(vals.max()-1,-neg.min(),exc.max())
            if score<best[0]:best=(score,x.copy())
            ncalls+=1
            if ncalls%35==0 and vals.max()<1.001 and score<.002 and certify(b,mats):
                best=(score,x.copy());raise Found
            return loss,tangent(grad).ravel()
        try:
            r=minimize(fun,x,jac=True,method='L-BFGS-B',
                       options={'ftol':1e-17,'gtol':1e-10,'maxcor':8,'maxiter':1300})
            x=r.x
            if certify(tangent(x)+1/n,mats): return True,x
            print("target",target,"evaluations",ncalls,"objective",r.fun,flush=True)
        except Found:return True,best[1]
        except Expired:break
    print("no verified density; best numerical residual",best[0],"calls",ncalls,flush=True)
    return False,best[1]

start=monotonic();a=F(1,2)
fixed=[chart(-a,-a),chart(-a,a)]
x=np.zeros(N)
for eta,targets,until in [(F(3,8),[.975,.99,.997],70),
                          (F(1,8),[.995,.998,.9995],230),
                          (F(1,32),[.998,.9995],266)]:
    if monotonic()-start>until-4:continue
    print("eta",eta,flush=True)
    ok,y=seek([chart(a+eta,a-eta),*fixed],targets,start+until,x)
    if ok:x=y
```


