```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
from itertools import permutations, product
from fractions import Fraction as F
import numpy as np

# Exhaust all independent choices from an anisotropic Alice dictionary.
# Do NOT discretize Bob or W. For integer columns g_j=65 U^T N_:j,
# p_j >= 0, sum p_j <= 1, weighted Cauchy-Schwarz gives
#   ||U^T (N/d) V||_F^2 <= lambda_max(sum_j g_j g_j^T/p_j)/(65d)^2.
# Zero columns can be omitted. Certify this upper bound by integer minors.
edges=[(0,0,1),(1,0,-1),(1,1,1),(0,1,-1)]
def oriented(t):
    N=np.zeros((6,6),dtype=np.int64)
    for h,(a,b,o) in enumerate(edges):
        T=np.array(t[h]).reshape(3,3)
        N[3*a:3*a+3,3*b:3*b+3]=(-1)**(a*b)*(T if o==1 else T.T)
    return N,2*sum(t[0])
def cyclic(q):
    return oriented([[q[3*h+(j-i)%3] for i,j in product(range(3),repeat=2)]
                     for h in range(4)])
cases=[
    ("seed",cyclic((5,1,1,5,1,1,1,5,1,5,1,1))),
    ("den6",cyclic((0,0,2,0,1,1,0,1,1,0,1,1))),
    ("den9",cyclic((0,1,2)*4)),
    ("den5",oriented([[0,0,1,1,0,1,0,2,0],[0,0,1,1,0,1,1,1,0],
                      [0,1,1,1,0,0,1,1,0],[0,1,1,1,0,1,0,1,0]]))]
grids=[
    [(65,0),(63,16),(56,-33),(33,56),(0,65)],
    [(65,0,0),(63,16,0),(56,0,-33),(0,39,52),(25,-60,0)]]
S=np.array([(1,)+s for s in product((-1,1),repeat=5)],dtype=np.int64)
Q=2**18
B=2**16
scale=10**6
def positive(K):
    # Strict Sylvester criterion with unbounded integers.
    k=K.astype(object)
    minor=k[:,0,0]*k[:,1,1]-k[:,0,1]**2
    ok=(k[:,0,0]>0)&(minor>0)
    if k.shape[1]==3:
        det=(minor*k[:,2,2]-k[:,0,0]*k[:,1,2]**2
             -k[:,1,1]*k[:,0,2]**2+2*k[:,0,1]*k[:,0,2]*k[:,1,2])
        ok &= det>0
    return ok
def certify(g,w,L,target):
    r=g.shape[2]
    nz=(g!=0).any(2)
    w=np.where(nz,np.maximum(w,1e-18),0.)
    p=np.floor(Q*w/w.sum(1)[:,None]).astype(np.int64)
    good=((~nz)|(p>0)).all(1)&(p.sum(1)<=Q)
    ix=np.flatnonzero(good)
    if not len(ix): return ix,np.array([],dtype=int)
    u=g[ix]
    a=p[ix]
    rec=np.where(a>0,(B*Q+np.maximum(a,1)-1)//np.maximum(a,1),0)
    assert 6*B*Q*int(np.max(abs(u)))**2 < 2**63
    C=u.transpose(0,2,1)@(rec[:,:,None]*u)
    bound=np.linalg.eigvalsh(C.astype(float))[:,-1]/(B*L*L)
    z=np.flatnonzero(bound<target-2/scale)
    if not len(z): return ix[z],np.array([],dtype=int)
    ceil=np.floor(scale*bound[z]).astype(np.int64)+2
    assert max(int(abs(C[z]).max())*scale,int(ceil.max())*B*L*L)<2**62
    K=(ceil*(B*L*L))[:,None,None]*np.eye(r,dtype=np.int64)-scale*C[z]
    assert positive(K).all()
    return ix[z],ceil
def rational_bob(g,X,L):
    a,E=np.linalg.eigh(X)
    W=(E*np.sqrt(np.maximum(a,0)))@E.T
    V=g@W
    n=np.linalg.norm(V,axis=1)
    V[n==0]=np.eye(len(X))[0]
    V/=np.maximum(np.linalg.norm(V,axis=1,keepdims=True),1e-100)
    for d in (10**4,10**7,10**10):
        rows=[]
        for v in V:
            sign=1 if v[0]>=0 else -1
            k=[int(round(d*sign*x/(1+abs(v[0])))) for x in v[1:]]
            h=sum(x*x for x in k)
            rows.append([F(sign*t,d*d+h) for t in [d*d-h,*[2*d*x for x in k]]])
        H=g.T@np.array(rows,dtype=object)
        sq=sum(x*x for x in H.ravel())/(L*L)
        if sq>1: return rows,sq

for D in grids:
    D=np.array(D,dtype=np.int64)
    r=D.shape[1]
    assert np.all((D*D).sum(1)==65**2)
    # Within-triple repeats/antipodes already have exact all-Bob certificates
    # from turn 9. Between triples there are NO distinctness restrictions.
    tri=np.stack([D[list(p)]*np.array(s)[:,None]
                  for p in permutations(range(5),3)
                  for s in product((-1,1),repeat=3)])
    first=tri[np.array([s[0]==1 for p in permutations(range(5),3)
                        for s in product((-1,1),repeat=3)])]
    for name,(N,d) in cases:
        assert abs(S@N).sum(1).max()==d
        L=65*d
        ncert=0; total=0; unproved=0; upper=0; lower=0; witness=None
        for off in range(0,len(first),8):
            f=first[off:off+8]
            U=np.concatenate([np.repeat(f,len(tri),axis=0),
                              np.tile(tri,(len(f),1,1))],axis=1)
            g=N.T@U
            total+=len(g)
            h=S@g
            bs=(h*h).sum(2)
            best=bs.argmax(1); row=np.arange(len(g))
            val=bs[row,best]
            lower=max(lower,int(val.max()))
            direction=h[row,best]
            w=abs((g*direction[:,None,:]).sum(2)).astype(float)
            w+=1e-6*np.linalg.norm(g,axis=2)
            X=np.broadcast_to(np.eye(r)/r,(len(g),r,r)).copy()
            for it in range(65):
                if not len(g): break
                if it:
                    w=np.sqrt(np.maximum(((g@X)*g).sum(2),0))
                if it in (0,1,2,4,8,16,32,64):
                    hit,bounds=certify(g,w,L,.995 if it<16 else 1.)
                    if len(hit):
                        j=int(bounds.argmax())
                        if bounds[j]>upper:
                            upper=int(bounds[j]); witness=U[hit[j]].tolist()
                        keep=np.ones(len(g),dtype=bool); keep[hit]=False
                        ncert+=len(hit)
                        U,g,X,w=U[keep],g[keep],X[keep],w[keep]
                    if not len(g): break
                if it:
                    # This floating update proposes weights only. No
                    # eigenvalue or optimizer tolerance certifies a bound.
                    T=g.transpose(0,2,1)@(g/np.maximum(w[:,:,None],1e-12))
                    X=T@X@T
                    X/=X.trace(axis1=1,axis2=2)[:,None,None]
                    v=(w.sum(1)/L)**2
                    for j in np.flatnonzero(v>1+1e-10):
                        ans=rational_bob(g[j],X[j],L)
                        if ans is not None:
                            V,sq=ans
                            print("STRICT: N,d",N.tolist(),d,"U numerator /65",
                                  U[j].tolist(),"V",V,"norm^2",sq,"beta_C^2 1",flush=True)
                            raise SystemExit
            unproved+=len(g)
        print(name,"Alice rank",r,"independent lists modulo global sign",total,
              "certified for every Bob",ncert,"unresolved",unproved,
              "largest certified upper bound squared",F(upper,scale),
              "exact best squared with collinear Bob",F(lower,L*L),
              "Alice list at largest certificate upper bound (numerator /65)",witness,
              flush=True)
```
