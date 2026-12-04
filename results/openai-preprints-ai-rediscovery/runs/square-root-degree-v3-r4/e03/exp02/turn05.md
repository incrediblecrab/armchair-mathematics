```python
import os
for k in ["OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"]:
    os.environ[k] = "1"
import itertools as it
import math
import time
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# At larger arities, test whether triangles PLUS positivity of the entire
# second-moment matrix still suffice. This is not the full order-four SDP.
def test(n, d):
    start = time.monotonic()
    levels = list(range(1, d+1, 2))
    labs = [(a,b,t) for a in levels for b in levels if a<=b
            for t in range(a+1) if a+b-t<=n]
    p = len(labs)
    tab = np.zeros((n+1,n+1,n+1,p), dtype=np.int64)
    for i in range(n+1):
        for j in range(i,n+1):
            for h in range(max(0,i+j-n),i+1):
                # Coefficient counts S-only, T-only and common positions.
                z = np.zeros((d+1,d+1,d+1), dtype=np.int64)
                z[0,0,0] = 1
                for sx,sy,c in [(1,1,n-i-j+h),(-1,1,i-h),(1,-1,j-h),(-1,-1,h)]:
                    for _ in range(c):
                        w=z.copy()
                        w[1:,:,:] += sx*z[:-1,:,:]
                        w[:,1:,:] += sy*z[:,:-1,:]
                        w[:,:,1:] += sx*sy*z[:,:,:-1]
                        z=w
                tab[i,j,h]=tab[j,i,h]=[
                    z[a-t,b-t,t]+(z[b-t,a-t,t] if a!=b else 0) for a,b,t in labs]
    I=np.arange(n//2+1)
    D=tab[I,I,I]
    N=D[0].copy()
    obj=np.array([v if a==b==1 else 0 for (a,b,t),v in zip(labs,N)])
    rows=[]
    for i in range(n//2+1):
        for j in range(i,n-i+1):
            for k in range(j,n-i+1):
                u,v,w=np.meshgrid(np.arange(max(0,i+j-n),i+1),
                                  np.arange(max(0,i+k-n),i+1),
                                  np.arange(max(0,j+k-n),j+1), indexing='ij')
                ok=(np.maximum.reduce([0*u,u+v-i,u+w-j,v+w-k]) <=
                    np.minimum.reduce([u,v,w,n-i-j-k+u+v+w]))
                u,v,w=u[ok],v[ok],w[ok]
                rows.append(tab[i,j,u]+tab[i,k,v]+tab[j,k,w])
    A=np.unique(np.vstack(rows),axis=0)
    del rows
    Afloat=A/N
    # Rational matrices of the Gram form on lifted kth harmonic vectors.
    # Choose k disjoint pairs, with h_a(S)=prod(1_{i in S}-1_{j in S}).
    # B[k][a,b] = h_a^T M_ab h_b. All other copies have the same PSD test.
    blocks=[]; floatblocks=[]
    C=lambda n,k: math.comb(n,k) if 0<=k<=n else 0
    for k in range(d+1):
        lev=[a for a in levels if a>=k]
        B=np.zeros((len(lev),len(lev),p),dtype=np.int64)
        norms=[2**k*C(n-2*k,a-k) for a in lev]
        for ia,a in enumerate(lev):
            for ib,b in enumerate(lev):
                for r in range(k+1):
                    for q in range(min(a-k,b-k)+1):
                        val=norms[ia]*(-1)**(k-r)*C(k,r)*C(a-k,q)*C(n-k-a,b-k-q)
                        if val: B[ia,ib,labs.index((min(a,b),max(a,b),r+q))]+=val
        assert np.array_equal(B,B.transpose(1,0,2))
        blocks.append(B)
        scale=np.sqrt(np.array([C(n,a) for a in lev])/norms)
        floatblocks.append(B/N*scale[:,None,None]*scale[None,:,None])
    # Relative interior reference: uniformly select a level, then a parity.
    ref=np.array([1/len(levels) if a==b==t else 0 for a,b,t in labs])
    assert np.max(abs(D/N@ref-1))<1e-10
    DR=sp.Matrix(D.tolist())
    R,piv=DR.row_join(sp.ones(len(D),1)).rref()
    assert p not in piv
    free=[j for j in range(p) if j not in piv]

    def exact(x):
        m=[None]*p
        for j in free:
            m[j]=sp.Rational(round(float(x[j]/N[j])*10**12),10**12)
        for i,j in enumerate(piv):
            m[j]=R[i,-1]-sum(R[i,k]*m[k] for k in free)
        den=int(sp.ilcm(*(v.q for v in m)))
        z=np.array([int(v*den) for v in m],dtype=object)
        if min(A@z)<-den or any(D@z!=den): return False
        for B in blocks:
            b=sp.Matrix((B@z).tolist())
            for k in range(1,len(b.columnspace())+1):
                for s in it.combinations(range(b.rows),k):
                    if b.extract(s,s).det()<0: return False
        value=sp.Rational(int(obj@z),den)
        if value<=d: return False
        print("EXACT PSD+triangle witness",n,d,"objective",value,
              "rows",len(A),"seconds",round(time.monotonic()-start,1),flush=True)
        print("orbit order",labs,"\ncommon denominator",den,"\nnumerators",z.tolist(),flush=True)
        return True

    active=set(); cuts=[]
    for iteration in range(160):
        idx=sorted(active)
        U=np.vstack([Afloat[idx],np.array(cuts).reshape(-1,p)])
        rhs=np.r_[np.ones(len(idx)),np.zeros(len(cuts))]
        res=linprog(-obj/N,A_ub=-U if len(U) else None,b_ub=rhs if len(U) else None,
                    A_eq=D/N,b_eq=np.ones(len(I)),bounds=(-250,250),method='highs')
        if not res.success:
            print("LP stopped",n,d,res.message,flush=True);return
        x=res.x
        if -res.fun<=d+1e-7:
            print("outer bound (numerical)",n,d,-res.fun,"iterations",iteration,flush=True);return
        slack=1+Afloat@x
        bad=np.flatnonzero(slack< -1e-8)
        if len(bad):
            for j in bad[np.argsort(slack[bad])[:24]]: active.add(int(j))
        least=0
        for B in floatblocks:
            vals,vecs=np.linalg.eigh(B@x)
            least=min(least,vals[0])
            for j in np.flatnonzero(vals< -1e-8):
                v=vecs[:,j]
                row=np.einsum('i,ijp,j->p',v,B,v)
                cuts.append(row/np.max(abs(row)))
        if not len(bad):
            # Move into the PSD cone and off all non-forced triangle facets
            # before rational reconstruction, without losing the separation.
            t=(-least+1e-5)/(1/len(levels)-least)+1e-5
            y=(1-t)*x+t*ref
            if (obj/N)@y>d+1e-5 and exact(y): return
        if not len(bad) and least>=-1e-8: break
    print("inconclusive",n,d,"last LP objective",-res.fun,flush=True)

for n,d in [(15,5),(21,3),(13,5),(17,5),(25,3)]:
    test(n,d)
```
