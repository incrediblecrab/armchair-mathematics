```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

from collections import defaultdict
from itertools import product
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize
from scipy.special import logsumexp

R = np.array(sorted(v for v in product((-1,0,1),repeat=4)
                    if sum(x!=0 for x in v) in (2,4)
                    and next(x for x in v if x)==1),dtype=int)
specs={15:(6,[5,9,10,11,17]),25:(10,[4,5,9,10,11,13,15,18])}

def optimize(rid,d0,I):
    B=R[I].T
    m=len(I)
    ix=np.arange(1<<(4+m))
    S=1-2*((ix[:,None]>>np.arange(4+m))&1)
    d=d0-((S[:,:4]@B)*S[:,4:]).sum(axis=1)
    T=np.flatnonzero(d==0)
    Z=np.flatnonzero(d>0)
    ti=np.full(len(ix),-1,dtype=int); ti[T]=np.arange(len(T))
    zi=np.full(len(ix),-1,dtype=int); zi[Z]=np.arange(len(Z))
    Dinv=1/d[Z]
    H=np.zeros((len(T),len(Z)))
    var_i=[];var_j=[];var_k=[];var_v=[]
    init=[]
    for i,j in zip(*np.nonzero(B)):
        a,b=1<<int(i),1<<(4+int(j))
        for v in ix[(ix&(a|b))==0].tolist():
            pairs=((v,v^a^b),(v^a,v^b))
            typ=[int(d[x]>0)+int(d[y]>0) for x,y in pairs]
            # No tight-tight term. If both diagonals are allowed, leave
            # their split free, even when only one meets the tight set.
            if 1 not in typ: continue
            both=min(typ)>0
            if both:
                k=len(init)
                g=[(int(d[x])+int(d[y]))*(o==max(typ)) for (x,y),o in zip(pairs,typ)]
                init.append(g[0]/sum(g))
            for l,((x,y),o) in enumerate(zip(pairs,typ)):
                if o!=1: continue
                if d[x]: x,y=y,x
                u,vv=ti[x],zi[y]
                if not both or l: H[u,vv]=2*B[i,j]
                if both:
                    var_i.append(u);var_j.append(vv);var_k.append(k)
                    var_v.append(2*B[i,j]*(1 if l==0 else -1))
    vI,vJ,vK,vV=map(np.array,(var_i,var_j,var_k,var_v))
    nK=len(init)
    # Only loose columns touched by at least one potentially nonzero entry.
    touched=(H!=0).any(0)
    touched[vJ]=True
    J=np.flatnonzero(touched)
    vJ=np.searchsorted(J,vJ); H=H[:,J]; Dinv=Dinv[J]
    N=len(T)
    parity=lambda v:(int(v&15).bit_count()%2,int(v>>4).bit_count()%2)
    blocks=[np.array([i for i,v in enumerate(T) if parity(v)==g],dtype=int)
            for g in product(range(2),repeat=2)]
    blocks=[b for b in blocks if len(b)]
    # At order t² add a product-state identity between opposite pairs
    # of each coordinate face. A tight-tight pair can be changed freely
    # if some other opposite pair is not tight-tight. On an entirely
    # tight face the signed sum of changes must vanish.
    groups=defaultdict(list)
    for block in blocks:
        for i in block:
            for j in block[block>i]:
                x,y=map(int,(T[i],T[j]))
                mask=x^y
                if mask.bit_count()<=4:
                    groups[x&y,mask].append((i,j))
    ei=[];ej=[];ek=[];ev=[]
    nE=0
    for (base,mask),pairs in sorted(groups.items()):
        full=len(pairs)==1<<(mask.bit_count()-1)
        for i,j in pairs[int(full):]:
            ei.append(i);ej.append(j);ek.append(nE);ev.append(1.)
            if full:
                u,v=pairs[0]
                ei.append(u);ej.append(v);ek.append(nE);ev.append(-1.)
            nE+=1
    eI,eJ,eK,eV=map(np.array,(ei,ej,ek,ev))
    print("id",rid,"tight/loose touched",H.shape,"split/E variables",nK,nE,
          "parity blocks",list(map(len,blocks)),flush=True)
    def calc(z,tau):
        h=H.copy()
        h[vI,vJ]+=vV*z[vK]
        hd=h*Dinv
        C=(hd@h.T)/d0
        e=np.bincount(eI*N+eJ,eV*z[nK:][eK],minlength=N*N).reshape(N,N)
        C+=e+e.T
        eig=[]; vec=[]
        for b in blocks:
            vv,V=eigh(C[np.ix_(b,b)],check_finite=False)
            eig.extend(vv);vec.append(V)
        eig=np.array(eig)
        if tau==0: return eig.max(),C,h
        logZ=logsumexp(eig/tau)
        weights=np.exp(eig/tau-logZ)
        P=np.zeros_like(C)
        j=0
        for b,V in zip(blocks,vec):
            P[np.ix_(b,b)]=(V*weights[j:j+len(b)])@V.T
            j+=len(b)
        g=(2/d0)*(P@hd)
        gK=np.bincount(vK,vV*g[vI,vJ],minlength=nK)
        gE=np.bincount(eK,2*eV*P[eI,eJ],minlength=nE)
        return logZ*tau,np.r_[gK,gE]
    z=np.r_[init,np.zeros(nE)]
    for tau in (.02,.004,.0008,.00016):
        res=minimize(calc,z,args=(tau,),method="L-BFGS-B",jac=True,
                     options={"maxiter":400,"ftol":2e-13,"gtol":2e-8,"maxcor":12},
                     bounds=[(-1.,2.)]*nK+[(-.5,.5)]*nE)
        z=res.x
        largest,C,h=calc(z,0)
        print("id",rid,"tau",tau,"steps",res.nit,"largest",round(largest,10),
              "split range",np.round([z[:nK].min(),z[:nK].max()],5).tolist(),
              "max E",round(float(abs(z[nK:]).max()),6),flush=True)
        if largest<.48: break
    if largest<.4999:
        # Exact positive pivots after rational rounding; matrix units are
        # 1/(d0*L²*lcm(gaps)). This certifies the leading coefficient only.
        from math import lcm
        L=16384
        a=np.rint(z[:nK]*L).astype(np.int64)
        ee=np.rint(z[nK:]*L).astype(np.int64)
        hi=np.rint(H*L).astype(np.int64)
        hi[vI,vJ]+=vV*a[vK]
        common=lcm(*map(int,d[Z[J]]))
        mult=common//d[Z[J]]
        scale=d0*L*L*common
        # Python integers avoid overflow in the Gram product and elimination.
        mats=[]
        e=np.zeros((N,N),dtype=np.int64)
        np.add.at(e,(eI,eJ),eV.astype(np.int64)*ee[eK])
        for b in blocks:
            h0=hi[b].astype(object)
            C0=(h0*mult)@h0.T + (e+e.T)[np.ix_(b,b)].astype(object)*(scale//L)
            mats.append(C0)
        def pd(A):
            A=A.copy()
            old=1
            for j in range(len(A)):
                pivot=A[j,j]
                if pivot<=0: return False
                if j+1<len(A):
                    new=A[j+1:,j+1:]*pivot-A[j+1:,j:j+1]*A[j:j+1,j+1:]
                    assert not (new%old).any()
                    A[j+1:,j+1:]=new//old
                old=pivot
            return True
        threshold=next((k for k in range(max(1,int(1000*largest)-1),501)
                        if all(pd(k*scale*np.eye(len(A),dtype=object)-1000*A)
                               for A in mats)),None)
        print("id",rid,"exact TT upper threshold /1000",threshold,flush=True)
for rid,(den,I) in specs.items():
    optimize(rid,den,I)
```
