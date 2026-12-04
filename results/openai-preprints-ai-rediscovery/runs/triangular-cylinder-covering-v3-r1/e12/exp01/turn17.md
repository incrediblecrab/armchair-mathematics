```python
from fractions import Fraction as F
from itertools import product
from math import lcm, sqrt
from time import monotonic
from hashlib import sha256
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, coo_matrix, hstack, vstack
from scipy.sparse.csgraph import maximum_flow

# Seek an actual dominated volume measure for the original surrounding menu.
# Integer arrangement vertices, outward-rounded chord lengths, and integer
# transportation rounding make the final certificate independent of LP tolerances.
nt,n,Q=16,7,2**18
s,i,j=np.indices((nt,n,n)).reshape(3,-1)
N=len(s)
h=np.where(s<nt//2,nt-1-s,s)
small=nt-h
E=[]; U=[]
for z,g in product(range(nt),range(n)):
    bot=z<nt//2
    E.append(((s==z)&((j if bot else i)==g))*h/(nt*n))
    U.append(((s==z)&((i if bot else j)==g))*small/(nt*n))
E=csr_matrix(E);U=csr_matrix(U)

def cross(a,b): return a[...,0]*b[...,1]-a[...,1]*b[...,0]
def vertices(e):
    seg=set()
    for cell in e.tolist():
        for k in range(8):
            for d in (1,2,4):
                if not k&d:
                    a,b=sorted((tuple(cell[k]),tuple(cell[k+d])))
                    if a!=b:seg.add((a,b))
    seg=np.array(sorted(seg),np.int64);A=seg[:,0]; V=seg[:,1]-A
    points=[np.column_stack((P,np.ones(len(P),np.int64))) for P in [A,A+V]]
    for k,(a,v) in enumerate(zip(A,V)):
        w=V[k+1:];D=cross(v,w);ix=np.flatnonzero(D)
        z=A[k+1:][ix]-a
        t=cross(z,w[ix])*np.sign(D[ix]);u=cross(z,v)*np.sign(D[ix]);D=abs(D[ix])
        keep=(t>=0)&(t<=D)&(u>=0)&(u<=D)
        D=D[keep];t=t[keep]
        P=np.column_stack((D[:,None]*a+t[:,None]*v,D))
        points.append(P//np.gcd.reduce(abs(P),axis=1)[:,None])
    return np.unique(np.vstack(points),axis=0)

def chart(p,q):
    D=lcm(2*nt*n,nt*p.denominator,nt*q.denominator)
    e=[]
    for dt,di,dj in product(range(2),repeat=3):
        t=s+dt
        X=np.where(s<nt//2,h,nt-t)
        Y=np.where(s<nt//2,t,h)
        e.append(np.stack((X*(2*(i+di)-n)*(D//(2*nt*n))-t*int(p*D/nt),
                           Y*(2*(j+dj)-n)*(D//(2*nt*n))-t*int(q*D/nt)),axis=1))
    e=np.stack(e,axis=1)
    pts=vertices(e)
    forms=[];tangent=[[],[]]
    for coord,sign,k in [(0,1,0),(0,-1,2),(1,1,0),(1,-1,1)]:
        base=e[:,k,coord]; m=sign*(e[:,k+4,coord]-base)
        tangent[coord].extend(base[m==0])
        forms.append((coord,sign,base,m))
    dup=[]
    for d,cs in enumerate(tangent):
        dup.append(np.any(pts[:,d,None]==pts[:,2,None]*np.unique(cs)[None,:],axis=1))
    assert Q*(np.max(abs(pts[:,:2]))+pts[:,2].max()*abs(e).max())<2**62
    out=[]
    for sx,sy in product((1,-1),repeat=2):
        ps=pts[((sx==1)|dup[0])&((sy==1)|dup[1])]
        for P in np.array_split(ps,1+len(ps)*N//200000):
            if not len(P):continue
            l=np.zeros((len(P),N),np.int64);r=np.full_like(l,Q)
            Z=P[:,2,None]
            for d,f,base,m in forms:
                v=f*(P[:,d,None]-Z*base)
                ip=m>0; im=m<0; iz=m==0
                r[:,ip]=np.minimum(r[:,ip],-((-Q*v[:,ip])//(Z*m[ip])))
                l[:,im]=np.maximum(l[:,im],(Q*v[:,im])//(Z*m[im]))
                ok=v[:,iz]>=(0 if f*(sx,sy)[d]>0 else 1)
                r[:,iz]=np.where(ok,r[:,iz],-1)
            M=np.maximum(r-l,0)
            out.append(csr_matrix(M[M.max(axis=1)>0].astype(np.int32)))
    return vstack(out,format='csr'), F(1,2)+p*p+q*q

def round_density(x):
    den=lcm(*range(1,nt)); out=[]
    for z,b in enumerate(x.reshape(nt,n,n)):
        L=int(h[z*n*n]); S=nt-L
        t=n*nt*den//L; u=n*nt*den//S
        B=np.floor(np.maximum(0,(b if z<nt//2 else b.T))*den).astype(np.int64)
        deficit=t-B.sum(axis=0); slack=u-B.sum(axis=1)
        assert min(deficit)>=0 and min(slack)>=0
        src=2*n;dst=src+1
        rows=[src]*n;cols=list(range(n));vals=deficit.tolist()
        for col,row in product(range(n),repeat=2):
            rows.append(col);cols.append(n+row);vals.append(1)
        rows+=list(range(n,2*n));cols +=[dst]*n;vals+=np.minimum(slack,n).tolist()
        G=coo_matrix((np.array(vals,np.int64),(rows,cols)),shape=(dst+1,dst+1)).tocsr()
        f=maximum_flow(G,src,dst)
        assert f.flow_value==sum(deficit)
        B+=f.flow[:n,n:2*n].toarray().T
        assert np.all(B.sum(axis=0)==t) and max(B.sum(axis=1))<=u and min(B.flat)>=0
        out.append(B if z<nt//2 else B.T)
    return np.stack(out).ravel(),den

def fit(mats,budget):
    start=monotonic()
    A=vstack([m.astype(float)*(sqrt(float(v))/(nt*Q)) for m,v in mats],format='csr')
    S=np.cumsum([0]+[m.shape[0] for m,_ in mats])
    sel=set(np.linspace(0,A.shape[0]-1,500,dtype=int))
    EE=hstack([E,csr_matrix((E.shape[0],1))]);UU=hstack([U,csr_matrix((U.shape[0],1))])
    for it in range(40):
        ix=np.array(sorted(sel))
        r=linprog(np.r_[np.zeros(N),1.],
                  A_ub=vstack([UU,hstack([A[ix],-np.ones((len(ix),1))])]),
                  b_ub=np.r_[np.ones(U.shape[0]),np.zeros(len(ix))],A_eq=EE,b_eq=np.ones(E.shape[0]),
                  method='highs',options={'time_limit':min(18.,max(2.,budget+start-monotonic()))})
        if not r.success:return r.message
        vals=A@r.x[:-1]; top=vals.max()
        if top<1.00001:
            b,d=round_density(r.x[:-1])
            assert int(b.max())*N*Q<2**62
            upper=[v*F(int((m@b).max()),Q*nt*d)**2 for m,v in mats]
            if max(upper)<1:
                return dict(rows=S[-1],iterations=it,density_den=d,
                            sha256=sha256(b.astype('<i4').tobytes()).hexdigest(),
                            exact_squared_line_bounds=list(map(str,upper)),
                            worst=sqrt(float(max(upper))))
        if r.fun>1.00001 or monotonic()-start>budget:return ('no certificate',r.fun,top,it)
        for a,b in zip(S,S[1:]):
            vv=vals[a:b]
            idx=np.flatnonzero(vv>r.fun+1e-8)
            if len(idx):
                sel.update(a+idx[np.argsort(-vv[idx])[:100]])
                sel.update(a+idx[np.linspace(0,len(idx)-1,min(50,len(idx)),dtype=int)])
    return ('limit',r.fun,top)

half=F(1,2)
bc=[chart(-half,-half),chart(-half,half)]
for eta,budget in [(F(1,8),130),(F(3,8),55),(F(1,32),35)]:
    A=chart(half+eta,half-eta)
    print("original five axes, eta",eta,fit([A,*bc],budget),flush=True)
```
