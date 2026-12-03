```python
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
import itertools as it
import math
from fractions import Fraction
from collections import Counter
import networkx as nx
import numpy as np

# Diagnose previously unresolved four-level partitions by exact subdivision.
# Instead of fixed Perron vectors, issue an adaptive rational witness whenever
# possible. Equalities inside a face are diagnosed separately from failed U.
codes=['I@UR|zeyW','IKNJlnYyW','IIe`}nj~?','I?LTMRo~w','I?LT]^u}W','IGL\\mrrzo','I@T|]ni{W','IKLT]Zr~?','IFHL]Zu}O','I@VfVe}vO','IHUuS~k{_','IB]leZRx_','I@R|uvi{W','I@VdUf|~_','I@Y]nfl}_','I@UmfZr~_','I@UmfVt~_','I@Um~Zr~?','I@UmfNx~_','I@UmfF|~_','I@U^F^u}_']
todo={6:['0111203322','0121103322'],1:['0101023232','0102112323'],
      3:['0000111233','0001023021','0001230321','0011100213','0011122213'],
      4:['0000111233','0000121133','0010012023','0010023013','0010121233'],
      15:['0111233220','0112233120','0121133220','0121233120','0121233210'],
      16:['0111233220','0112233120','0121133220','0121233120','0121233210'],
      17:['0012033213'],19:['0100233213','0102302312','0102320312','0102322310','0112133220']}
X=((np.arange(1024)[:,None]>>np.arange(10))&1)
def forms(A):
    ind=set(np.flatnonzero(((X@A)*X).sum(1)==0))
    col={s|a for s in {b|c for b in ind for c in ind} for a in ind}
    keep=[s for s in col if not any((s|1<<i) in col for i in range(10) if not s>>i&1)]
    ds=[]
    for s in keep:
        h=X[s]
        D=4*np.ones_like(A)-6*A-3*A*(1-np.outer(h,h))
        ds.append(D)
        for a in ind:
            if a&~s: continue
            for b in ind:
                if b&~s or a&b or b<a:continue
                c=s^a^b
                if c<b or c not in ind:continue
                P=X[[a,b,c]]
                ds.append(D-6*P.T@P+2*np.outer(h,h))
    for delta in ind:
        if (1023^delta) not in col: continue
        h=X[1023^delta];C=A*(1-np.outer(h,h))
        D=4*np.ones_like(A)-6*A-3*C
        for k in (3,5,7,9,11,13,15,16):
            ds.append(4*64**2*D+81*(64*k*C-k*k*np.ones_like(A)))
    return np.unique(ds,axis=0)

# Test a fixed (u,v) using only integer degree-4 or 6 polarizations.
# r(w) below is an affine lower bound on the unnormalized Perron root:
# 2 q(V_i,V_j) >= b_i h(V_j)+b_j h(V_i) on every generator pair.
def alphas(k):
    return [(i,j,l,k-i-j-l) for i in range(k+1) for j in range(k-i+1)
            for l in range(k-i-j+1)]
def table(d):
    beta=np.array([a for k in range(d+1) for a in alphas(k)])
    ix={tuple(a):i for i,a in enumerate(beta)}
    rows=[]
    for a in alphas(d):
        terms=[]
        for b in it.product(*(range(s+1) for s in a)):
            c=(-1)**(d-sum(b))*math.prod(math.comb(x,y) for x,y in zip(a,b))
            terms.append((ix[b],c))
        rows.append(terms)
    # Descending finite difference coefficients, as a sparse-ish dense matrix.
    return beta,rows
tables={d:table(d) for d in (4,6)}

def certify_moment(A,Z,V):
    w=V@Z.T
    n=w.sum(1)
    w0=np.array(w,dtype=float);n0=w0.sum(1)
    center=(w0/n0[:,None]).mean(0)
    z=np.sqrt(center)
    eig,Q=np.linalg.eigh(A*np.outer(z,z))
    a=eig[:-1]
    y=np.maximum(1,np.rint(1024*abs(Q[:,-1])/z)).astype(int)
    uv=np.linalg.lstsq(np.c_[a*a,a**3],-a,rcond=1e-12)[0]
    guesses=[(round(256*max(0.,-sum(a**3)/sum(a**4))),0)]
    if min(uv)>0:guesses.append(tuple(round(256*t) for t in uv))
    yobj=y.astype(object)
    q=(w*yobj)@A@(w*yobj).T
    h=w@(yobj*yobj)
    r=[Fraction(q[i,i],h[i]) for i in range(4)]
    err=max((r[i]*h[j]+r[j]*h[i]-2*q[i,j])/(n[i]*h[j]+n[j]*h[i])
            for i in range(4) for j in range(i+1))
    S=2**24
    b=np.array([math.floor(S*(r[i]-err*n[i])) for i in range(4)],object)
    if min(b)<0:return None
    assert all(2*S*q[i,j]>=b[i]*h[j]+b[j]*h[i] for i in range(4) for j in range(i+1))
    for u,v in guesses:
        d=6 if v else 4
        beta,rows=tables[d]
        W=beta@w
        N=W.sum(1); R=beta@b
        M=A[None,:,:]*W[:,None,:]
        p2=M@M
        T={2:p2.trace(axis1=1,axis2=2),3:(p2@M).trace(axis1=1,axis2=2),
           4:(p2@p2).trace(axis1=1,axis2=2)}
        if d==6:
            p3=p2@M
            T.update({5:(p2@p3).trace(axis1=1,axis2=2),6:(p3@p3).trace(axis1=1,axis2=2)})
        co=[256**2,512*u,u*u+512*v,2*u*v,v*v]
        p=4*256**2*S**d*N**d
        for k in range(2,d+1):
            p-=9*co[k-2]*N**(d-k)*(S**d*T[k]-(S**(d-k)*R**k if k>2 else 0))
        if all(sum(c*p[i] for i,c in row)>=0 for row in rows):return d
    return None

def reduce(x):
    return x//math.gcd(*map(int,x))
def cover(A,ds,tag):
    Z=np.eye(4,dtype=int)[tag]
    D=np.unique(Z.T@ds@Z,axis=0)
    sizes=Z.sum(0)
    count=Counter()
    residuals=[]
    stack=[]
    # Sort tag weights first. This makes equality along w_i=w_j a face.
    for order in it.permutations(range(4)):
        V=np.array([[int(i in order[:j]) for i in range(4)] for j in range(1,5)],object)
        stack.append((V,0))
    while stack:
        V,k=stack.pop()
        if int(V.max())**2*int(np.max(abs(D)))*16<2**62:
            T=V.astype(np.int64)
        else:T=V
        if ((T@D@T.T)>=0).all(axis=(1,2)).any():
            count["D"]+=1;continue
        n=V@sizes
        Y=np.array(V/n[:,None],float)
        dist=((Y[:,None]-Y[None,:])**2)@sizes
        i,j=np.unravel_index(dist.argmax(),dist.shape)
        if dist[i,j]<.035 or k>=9:
            cert=certify_moment(A,Z,V)
            if cert:
                count["U"+str(cert)]+=1;continue
        if k>=24 or count["split"]>1100:
            residuals.append(Y.mean(0))
            if len(residuals)>=3:break
            continue
        mid=reduce(V[i]*n[j]+V[j]*n[i])
        for a in (i,j):
            H=V.copy();H[a]=mid;stack.append((H,k+1))
        count["split"]+=1
    return count,residuals,len(stack)
import time
start=time.monotonic()
for g,ts in todo.items():
    A=nx.to_numpy_array(nx.from_graph6_bytes(codes[g].encode()),dtype=int)
    D=forms(A)
    for s in ts:
        tag=np.array(list(map(int,s)))
        c,res,pending=cover(A,D,tag)
        print(g,s,dict(c),"unresolved",len(res)+pending,
              "first center",None if not res else res[0].round(6).tolist(),flush=True)
        if time.monotonic()-start>228:break
    if time.monotonic()-start>228:break
```
