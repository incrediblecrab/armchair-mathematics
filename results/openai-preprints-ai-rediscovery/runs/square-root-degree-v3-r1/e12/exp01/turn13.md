```python
from itertools import product, combinations, combinations_with_replacement
from functools import lru_cache
from math import comb,isqrt
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,hstack,vstack

# Recheck the six surviving (n,a,b) choices for a maximal pivot x.
# For y in N(x), link its pair table to the actual row xy: the five
# plus marks of xy must cover ALL x-free negative neighbors of y.
# An x-free N--N edge also requires mutual marks between two star rows.
R={
22:[(2,6,8),(3,6,11),(4,9,14),(5,12,16),(6,15,19),(7,18,22)],
23:[(2,6,10),(3,6,13),(4,9,15),(5,11,18),(6,14,20),(7,17,22)],
24:[(2,7,11),(3,6,13),(4,8,16),(5,11,19),(6,14,21),(7,17,23)],
25:[(2,7,12),(3,5,15),(4,8,17),(5,11,20),(6,14,22),(7,17,24)]}
caps0={
22:[53,50,46,43,39,35,30,25,19,13,7,0],
23:[53,50,47,43,39,35,30,25,19,13,7,0],
24:[53,51,47,43,39,35,30,25,19,13,7,0],
25:[53,51,48,44,39,35,30,25,19,13,7,0]}
caps1=[35,33,30,26,21,15]
@lru_cache(None)
def C(n,k):
    return comb(int(n),int(k)) if 0<=k<=n else 0
cap=np.array([(1+isqrt(1+8*i))//2 for i in range(531)])

def pairtables(n,a,b):
    chunks=[]
    for e,lo,hi in R[n]:
        for c in range(lo,hi+1):
            if (e,c)>(b,a): continue
            u,v,w,z=np.indices((min(a,c)+1,min(a,e)+1,min(b,c)+1,2)).reshape(4,-1)
            T=np.array([u,v,a-u-v,w,z,b-w-z,c-u-w,e-v-z,
                        53-a-b-c-e+u+v+w+z]).T.reshape(-1,3,3)
            T=T[T.min(axis=(1,2))>=0]
            for s,t in product(range(2),repeat=2):
                if not len(T): break
                I=[(2,2),(s,2),(2,t),(s,t)]
                P=np.array([5-(i==0)-(j==0) for i,j in I])
                M=np.array([2-(i==1)-(j==1) for i,j in I])
                X=np.array([T[:,i,j] for i,j in I])
                h=np.minimum(n-2,np.maximum(np.max((X>0)*(P+M)[:,None],axis=0),cap[(P*M)@X]))
                one=(M==1)@X
                good=((M==0)@X<=1)&(2*(P*(M==1))@X>=one*(one-1))
                if s==t==1:
                    for z,tb in enumerate([caps0[n],caps1]):
                        good &= (X[3]!=z)|((one<len(tb))&(X[0]<=np.array(tb)[one.clip(0,len(tb)-1)]))
                for h0 in np.unique(h):
                    H=np.flatnonzero((h==h0)&good)
                    if not len(H):continue
                    L=np.array([[C(h0-int(p+m),k-int(m)) for p,m in zip(P,M)]
                                for k in range(h0+1)])
                    Y=X[:,H]
                    ok=(L@Y<=np.array([C(h0,k) for k in range(h0+1)])[:,None]).all(axis=0)
                    for i in np.flatnonzero(M==0):
                        for r in (1,2):
                            ok&=(Y[i]==0)|((M==r)@Y<=C(h0,r)-C(h0-int(P[i]),r))
                    good[H]=ok
                T=T[good]
            if len(T):chunks.append(T)
    return np.concatenate(chunks)

def test(n,a):
    b=7; Z=n-1-b; Q=[a,b,53-a-b]
    W0=pairtables(n,a,b)
    # P0 = marks in N of the row xy (zero for y outside N).
    # D0 = free negative neighbors of y in N. Different from y's
    # positive degree in the negative-support graph.
    ws=[]; ps=[]; ds=[]
    for p,d in product(range(6),range(8)):
        N=W0[:,1,1]; K=W0[:,1,0]; F=W0[:,2,1]
        ok=(d<=F)&(d<=b-N)
        ok&=np.where(N==1,(d<=p+K-b+1)&(F-d<=5-p),(p==0)&(d<=K))
        if ok.any():
            ws.append(W0[ok]);ps.extend([p]*int(ok.sum()));ds.extend([d]*int(ok.sum()))
    W=np.concatenate(ws); P0=np.array(ps);D0=np.array(ds)
    N=W[:,1,1]; K=W[:,1,0]; F=W[:,2,1]
    states=sorted(set(zip(N.tolist(),K.tolist())))
    tt=[]
    for t in range(3):
        for j in range(3-(t==1)):
            if t==1 and j!=1:continue
            for p in range(6-(t==0)):
                if p+j>b or 7-(t!=2)-p-j>Z:continue
                if t!=2:tt.append((t,p,j,None,None));continue
                for u,v in combinations_with_replacement(states,2):
                    if u[0]+v[0]==j and p+u[1]+v[1]>=b:
                        tt.append((t,p,j,u,v))
    T,P,J=np.array([r[:3] for r in tt]).T
    V=len(W); U=len(tt)
    wc=[];rc=[];bs=[];eql=[]
    def con(w,r,h,eq=False):
        wc.append(csr_matrix(np.broadcast_to(w,(V,)),dtype=np.int64))
        rc.append(csr_matrix(np.broadcast_to(r,(U,)),dtype=np.int64))
        bs.append(int(h));eql.append(eq)
    con(1,0,n-1,True);con(N,0,b,True)
    for t in range(3):
        con(0,T==t,Q[t],True)
        for i,k in enumerate([5-(t==0),2-(t==1)]):
            con(W[:,t,i],0,Q[t]*k,True)
            con(N*W[:,t,i],-(T==t).astype(int)*(P if i==0 else J),0,True)
    for p in range(6):
        con((N==1)&(P0==p),-((T==1)&(P==p)).astype(int),0,True)
    for u in states:
        sites=(N==u[0])&(K==u[1])
        mult=np.array([int(v==u)+int(w==u) for t,p,j,v,w in tt])
        con(sites*F,-mult,0,True)
        con(sites*D0,-mult*(J-u[0]),0,True)
    # Within each of the three free-edge families (NN,NO,OO), at site y
    # the number of such edges is known, not just upper bounded.
    # Column W[y,free,+] is a budget of plus marks shared by the three.
    # Allocate these marks explicitly. Per-class count depends on the
    # location of y; enforce its maximum possible (negative and positive
    # incidence at y are disjoint). Even aggregated by free-edge class
    # this allows all six cross-conflict demands to be imposed together.
    fdeg=[np.where(N==0,F-D0,0),np.where(N==0,D0,F-D0),np.where(N==1,D0,0)]
    x=np.array([[a,0],[0,b],[0,0]])
    for i,j in combinations(range(3),2):
        con(-(W[:,i,0]*W[:,j,1]+W[:,i,1]*W[:,j,0]),0,-Q[i]*Q[j]+x[i,0]*x[j,1]+x[i,1]*x[j,0])
    for mask in range(1,8):
        I=[i for i in range(3) if mask>>i&1]
        m=sum(Q[i] for i in I)
        S=W[:,I,:].sum(axis=1);ab=S[:,0]*S[:,1]
        X=x[I].sum(axis=0);h=X[0]*X[1]
        for j in range(5):
            k=C(j+1,2)
            con(-ab-k*(ab>0),0,-C(m,2)-j*m+k+h+k*int(h>0))
    for s,i,k in product(range(2),range(b+1),range(Z+1)):
        col=[int(t==s or t==2)*C(b-p-j,i-j)*C(Z-(7-(t!=2)-p-j),k-(2-(t==1)-j))
             for t,p,j,_,_ in tt]
        if any(col):con(0,col,C(b,i)*C(Z,k))
    # For any subset of the three free-edge families, all its + marks
    # at a site are at most W[free,+]. Charge its internal pairs using
    # the exact negative degree into that subset, with a second budget
    # for the known total number of + marks in N and outside. For any
    # chosen lambda, d <= lambda+(d-lambda)_+ gives a linear cut.
    for mask in range(1,8):
        incl=[i for i in range(3) if mask>>i&1]
        deg=sum(fdeg[i] for i in incl)
        rows=(T==2)&np.isin(J,incl)
        npmarks=P;nomarks=5-P
        for ell in (0,2,4,6):
            for m in (0,2,4,6):
                lam=np.where(N==1,ell,m)
                extra=np.maximum(0,deg-lam)*W[:,2,0]
                for h in (3,6,9,12,15,18,21):
                    con(-extra,rows*(h-ell*npmarks-m*nomarks),C(h+1,2))
    X=hstack([vstack(wc),vstack(rc)]).tocsr()
    g=np.array(bs);eq=np.array(eql)
    # Solve the primal, with a unit-scaled violation variable, to avoid
    # an LP with tens of thousands of dual constraints in dense form.
    # Get a genuine integer separation from the returned multipliers.
    scale=np.maximum(1,np.maximum(abs(g),abs(X).max(axis=1).toarray().ravel()))
    from scipy.sparse import diags
    A=(diags(1/scale)@X).tocsr(); f=g/scale
    A0=vstack([A[~eq],A[eq],-A[eq]]).tocsr(); g0=np.r_[f[~eq],f[eq],-f[eq]]
    res=linprog(np.r_[np.zeros(V+U),1.],A_ub=hstack([A0,-np.ones((len(g0),1))]),
                b_ub=g0,bounds=(0,None),method="highs")
    if not res.success or res.fun<1e-8:
        print("n",n,"a",a,"pair tables",len(W0),"expanded",V,"open",res.message,flush=True)
        return
    l=-res.ineqlin.marginals
    k=(~eq).sum();e=eq.sum()
    y=np.zeros(len(g),dtype=np.int64)
    y[~eq]=np.maximum(0,np.rint(1e12*l[:k]/scale[~eq])).astype(np.int64)
    y[eq]=np.rint(1e12*(l[k:k+e]-l[k+e:])/scale[eq]).astype(np.int64)
    nz=np.flatnonzero(y)
    c=np.array(X[nz].T@np.array(y[nz],dtype=float))
    # Reduce to nonzero dual rows, check with unbounded Python integers.
    D=X[nz].T.tocsr()
    if int(abs(D).sum(axis=1).max())*int(max(abs(y)))<2**62:
        c=D@y[nz]
    else:
        c=np.array(D.toarray(),dtype=object)@y[nz].astype(object)
    margin=(n-1)*int(min(c[:V]))+53*int(min(c[V:]))-sum(int(g[i])*int(y[i]) for i in nz)
    print("n",n,"a",a,"pair tables",len(W0),"expanded",V,"dual rows",len(nz),
          "integer separation margin",margin,"exact exclusion",margin>0,flush=True)

for n,a in [(22,22),(23,22),(24,22),(24,23),(25,22),(25,23)]:
    test(n,a)
```
