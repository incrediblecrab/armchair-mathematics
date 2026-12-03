```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import time
from itertools import combinations
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# 4x is in the hypersimplex {0<=u_i<=1, sum u_i=4}. Triangulate it
# using the order of the fractional parts of its ten internal prefix sums.
# A vertex is a 4-set. Raising one prefix from 0 to 1 moves one token
# one step to the left. The cells cover the CLOSED hypersimplex, ties included.
n=11; full=(1<<n)-1
ids=np.arange(full+1); V=((ids[:,None]>>np.arange(n))&1).astype(np.int64)
sz=V.sum(1); sets=ids[sz==4]; X=V[sets]; nv=len(X)
vid=np.full(full+1,-1,int); vid[sets]=np.arange(nv)
pairs=list(combinations(range(n),2))
I=np.eye(n,dtype=np.int64); J=np.ones(n,np.int64)
u,v=np.triu_indices(11)
start=time.monotonic()
m=sets[((sets&1)==0)&((sets>>10)==1)]
used=np.zeros(len(m),np.int16)
cells=vid[m,None].astype(np.int16)
for step in range(10):
    ns=[]; ms=[]; cs=[]
    for j in range(10):
        keep=((used&(1<<j))==0)&(((m>>j)&3)==2)
        b=m[keep]^(3<<j)
        ns.append(used[keep]|(1<<j));ms.append(b)
        cs.append(np.column_stack((cells[keep],vid[b].astype(np.int16))))
    used=np.concatenate(ns);m=np.concatenate(ms);cells=np.vstack(cs)
assert cells.shape==(455192,11) and np.all(used==1023)
assert np.all((sets[cells[:,0]]&1)==0) and np.all((sets[cells[:,-1]]&1)==1)
print("exact full-dimensional simplices",len(cells),flush=True)

def omega(a):
    w=[0]*(1<<n)
    for s in range(1,len(w)):
        b=s&-s;t=s^b
        w[s]=max(w[t],1+w[t&a[b.bit_length()-1]])
    return np.array(w)
def part(w):
    return np.any(((w<=1)&(w[::-1]<=3))|((w<=2)&(w[::-1]<=2)))
def pack(b):
    return np.packbits(b,axis=-1,bitorder="little")
def linear_pass(idx,R):
    B=pack(np.ascontiguousarray(R.T<=0))
    good=[]
    for l in range(0,len(idx),2048):
        ix=idx[l:l+2048]
        b=B[cells[ix,0]].copy()
        for j in range(1,11):b&=B[cells[ix,j]]
        good.append(ix[~np.any(b,axis=1)])
    return np.concatenate(good) if good else idx

def quad_pass(idx,rows):
    if not len(idx) or not len(rows):return idx
    for l in range(0,len(rows),160):
        R=np.array(rows[l:l+160],dtype=np.int64)
        # Each ray is 1_S/4. Multiplication by 16 clears its two factors.
        B=pack(np.ascontiguousarray(((X@R)@X.T).transpose(1,2,0)<=0))
        out=[]
        for z in range(0,len(idx),2048):
            ix=idx[z:z+2048];c=cells[ix]
            b=B[c[:,0],c[:,0]].copy()
            for a,j in zip(u[1:],v[1:]):
                b&=B[c[:,a],c[:,j]]
            out.append(ix[~np.any(b,axis=1)])
        idx=np.concatenate(out)
        if not len(idx):break
    return idx

def run(h,deadline):
    a=[0]*n
    for j,(s,t) in enumerate(pairs):
        if int(h,16)>>j&1:a[s]|=1<<t;a[t]|=1<<s
    w=omega(a);assert w[-1]==4 and not part(w)
    A=np.array([[(z>>j)&1 for j in range(n)] for z in a],np.int64)
    M=np.zeros_like(A)
    for s,t in pairs:
        if A[s,t]:
            a[s]^=1<<t;a[t]^=1<<s
            M[s,t]=M[t,s]=int(part(omega(a)))
            a[s]^=1<<t;a[t]^=1<<s
    # Rational Gram oracle; all residuals use the worse optional state.
    def fitted(E,N,W,q=32,steps=34):
        rho=max(.001,2*np.sqrt(np.mean(W**2)))
        P=rho/(rho+2*W)
        Z=np.zeros_like(W,dtype=float);U=Z.copy()
        for _ in range(steps):
            z=P*(Z-U); z1=z+P-1
            T=np.where(N,z1,np.where(E,np.minimum(z,np.maximum(z1,-.5)),z))
            ev,B=np.linalg.eigh(T+U)
            Z=(B*np.maximum(ev,0))@B.T;U+=T-Z
        H=np.rint(q*B*np.sqrt(np.maximum(ev,0))).astype(np.int64)
        return H@H.T
    def residual(K,q2):
        return 16*np.where(M,(q2*A+K)**2,np.maximum(K*K,(q2*A+K)**2))-9*q2**2

    P=[*(J-4*I)]
    for j in range(n):
        for p,q in ((0,1),(1,16),(1,8),(3,16),(1,4)):
            P.append(16*(q-p)**2*A[j]-9*q*q*I[j]-9*q*(q-2*p)*J)
    tang=np.array(P)@X.T
    idx=np.arange(len(cells))
    idx=linear_pass(idx,tang); nclip=len(idx)
    # Q=2E*C-C^2 entrywise; Qx=F1, C PSD, Cii>3/4 at a violation.
    # Since a ray has only four vertices, each relevant intersection
    # has order <=4. Compute its variational upper bound exactly.
    q=32; unit=q**4
    loss=np.zeros(full+1,np.int64)
    deg=V@A; inside=(deg*V).sum(1)
    for s in ids[(sz<=4)&(sz>0)]:
        k=int(w[s]); num=int(sz[s])**2*(k-1)**2*unit
        ub=(num+k*k-1)//(k*k)
        ii=np.flatnonzero(V[s]);E=A[np.ix_(ii,ii)];m0=M[np.ix_(ii,ii)]
        for K in (np.zeros_like(E),fitted(E,m0,np.ones(E.shape))):
            r=np.where(m0,(q*q*E+K)**2,np.maximum(K*K,(q*q*E+K)**2))
            ub=min(ub,int(r.sum()-np.sum(np.maximum(0,3*q*q//4-np.diag(K))**2)))
        loss[s]=inside[s]*unit-ub
    rect=unit*(deg[1:]@X.T)-loss[ids[1:,None]&sets[None,:]]-(9*unit//4)*sz[1:,None]
    LR=np.vstack([tang,rect])
    idx=linear_pass(idx,rect);nrect=len(idx)
    # For a surviving simplex use up to 12 of its coefficients in the
    # separation LP (here exactly 11). Each dual yields a new GLOBAL
    # row valid against all 330 vertex rays, so reuse it on other cells.
    rng=np.random.default_rng(20261203)
    rng.shuffle(idx)
    cache=[]; trials=0;linear_closed=0
    scales=np.maximum(1,abs(LR).max(1))
    LF=LR/scales[:,None]
    rest=[]; held=[]
    while len(idx) and trials<1200 and time.monotonic()<deadline-8:
        ix=int(idx[-1]);idx=idx[:-1];c=cells[ix]
        G=LF[:,c]
        which=np.r_[np.arange(len(tang)),len(tang)+np.argsort(G[len(tang):].mean(1))[:40]]
        cert=None
        for it in range(10):
            # Minimize the maximum coefficient of a convex combination
            # of the active rows. The primal has only 11 ray variables.
            lp=linprog(np.r_[np.zeros(11),-1.],A_ub=np.c_[-G[which],np.ones(len(which))],
                b_ub=np.zeros(len(which)),A_eq=[np.r_[np.ones(11),0]],b_eq=[1.],
                bounds=[(0,None)]*11+[(None,None)],method="highs-ds")
            assert lp.success
            if lp.x[-1]<=1e-9:
                y=np.rint((1<<48)*np.maximum(0,-lp.ineqlin.marginals)/scales[which]).astype(np.int64)
                nz=y>0
                if np.any(nz):
                    assert sum(int(z)*int(p) for z,p in zip(y[nz],scales[which[nz]]))<2**62
                    row=y[nz]@LR[which[nz]]
                    if max(row[c])<=0:cert=row;break
            val=G@lp.x[:-1]
            new=np.setdiff1d(np.argsort(val)[:20],which)
            if val.min()>1e-9 or not len(new):break
            which=np.r_[which,new]
        trials+=1
        if cert is None:
            held.append(ix)
        else:
            cache.append(cert);rest.append(cert);linear_closed+=1
            # Batch reuse for cheap linear bitset intersections.
            if len(rest)>=10:
                old=len(idx);idx=linear_pass(idx,np.array(rest));linear_closed+=old-len(idx)
                rest=[]
    idx=np.r_[idx,np.array(held,int)]
    if cache:idx=linear_pass(idx,np.array(cache))
    nlin=len(idx)
    print("linear",h,"remaining after clip, rectangle, cached duals",nclip,nrect,nlin,
          "LP trials, valid duals",trials,len(cache),"time",round(time.monotonic()-start,1),flush=True)
    if not len(idx):return 0

    # Quadratic Bernstein coefficients on the same simplices. K4-anchored
    # corrections extend its exact negative part by centered adjacency rows;
    # all K have a literal rational Gram factor even on equality faces.
    base=[];grams=[]
    for s in sets[w[sets]==4]:
        anchors=np.flatnonzero(V[s]); E=A[:,anchors]
        H=E.sum(1)[:,None]-4*E
        base.append(residual(H@H.T,16))
    for k in (3,6,9,10):
        for s in ids[sz==k]:
            b=V[s];p=int(w[s])
            base.append((p-1)**2*16*np.outer(b,b)+p*p*(16*A*(1-np.outer(b,b))-9))
    idx=quad_pass(idx,base);nb=len(idx)
    if len(idx):
        for b in np.vstack((np.ones(n),1+3*X,1+15*X[w[sets]==4])):
            W=np.outer(b,b).astype(float);W/=W.sum()
            grams.append(residual(fitted(A,M,W),32**2))
        idx=quad_pass(idx,grams)
    print("quadratic",h,"remaining after anchored Grams/cores and after fitted Grams",nb,len(idx),
          "of",len(cells),"Gram count",len(grams),"example unresolved simplex vertices",
          sets[cells[idx[0]]].tolist() if len(idx) else None,"elapsed",round(time.monotonic()-start,1),flush=True)
    # Directly inspect the hardest actual cell centers sampled, not LP
    # margins. Exact isolation for the largest strictly clipped center.
    if len(idx):
        sample=rng.choice(idx,min(5000,len(idx)),replace=False)
        bags=X[cells[sample]].sum(1)
        N=44
        strict=np.min(16*(N-bags)*(bags@A)-9*N*N,axis=1)>0
        bags=bags[strict]
        if len(bags):
            z=np.sqrt(bags)
            eig=np.linalg.eigvalsh(A*z[:,:,None]*z[:,None,:])
            f=np.sum(np.maximum(eig,0)**2,axis=1)
            ww=bags[f.argmax()].tolist()
            import sympy as sp
            poly=(sp.Matrix(A.tolist())*sp.diag(*ww)).charpoly().as_poly()
            roots=poly.intervals(eps=sp.Rational(1,10**11))
            lo=sum(m*l*l for (l,r),m in roots if l>0)
            hi=sum(m*r*r for (l,r),m in roots if r>0)
            print("strict surviving centers",len(bags),"sample leader",h,ww,
                  "s+/44² enclosures /10^12",sp.floor(10**12*lo/N**2),sp.ceiling(10**12*hi/N**2),
                  "omega",int(w[-1]),flush=True)
            if 16*lo>9*N*N:print("VIOLATION",poly,roots,lo,flush=True)
    return len(idx)

for h in ("357bf3bfafd7f8","3dfe76dedf5ff0","777b1fbfb7d3f0","3797df8fdfebf4",
          "3ed3dfbfafd3f0","5af6dfbfafd7f0","7763dfbfb7e3f0"):
    if time.monotonic()-start>222:break
    remain=run(h,min(start+254,time.monotonic()+52))
    print("complete template",h,remain==0,flush=True)
```
