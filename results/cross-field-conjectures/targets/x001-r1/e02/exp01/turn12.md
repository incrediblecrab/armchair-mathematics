```python
import os
for name in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[name] = "1"

import base64, zlib
from collections import defaultdict
from itertools import product
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize
from scipy.sparse import coo_matrix
from scipy.special import logsumexp

R = np.array(sorted(v for v in product((-1,0,1), repeat=4)
                    if sum(x != 0 for x in v) in (2,4)
                    and next(x for x in v if x) == 1), dtype=np.int64)
L = 1024

def run(rid, den, rays):
    B = R[rays].T
    n = 4+len(rays)
    ix = np.arange(1<<n)
    S = 1-2*((ix[:,None] >> np.arange(n)) & 1)
    d = den-((S[:,:4] @ B)*S[:,4:]).sum(axis=1)
    assert d.min() == 0
    T,Z = np.flatnonzero(d==0),np.flatnonzero(d)
    N = len(T)
    ti = np.full(len(ix),-1); ti[T] = np.arange(N)
    zi = np.full(len(ix),-1); zi[Z] = np.arange(len(Z))

    # Integer face split u means first diagonal gets 2 B_ij u/L
    # and second gets 2 B_ij (1-u/L). Their amplitude products agree.
    faces=[]; init=[]; vi=[]; vj=[]; vk=[]; vv=[]
    H=np.zeros((N,len(Z)))
    for i,j in zip(*np.nonzero(B)):
        a,b = 1<<int(i),1<<(4+int(j))
        coef = int(B[i,j])
        for v in ix[(ix&(a|b))==0].tolist():
            pairs=((v,v^a^b),(v^a,v^b))
            typ=[int(d[x]>0)+int(d[y]>0) for x,y in pairs]
            assert max(typ)>0
            k=-1
            if 1 in typ and min(typ)>0:
                k=len(init)
                g=[int(d[x]+d[y])*(o==max(typ)) for (x,y),o in zip(pairs,typ)]
                init.append(g[0]/sum(g))
                fixed=0
            elif typ[0]==typ[1]:
                fixed=L//2
            else:
                fixed=L if typ[0]>typ[1] else 0
            faces.append((pairs,coef,k,fixed))
            for l,((x,y),o) in enumerate(zip(pairs,typ)):
                if o!=1: continue
                if d[x]: x,y=y,x
                u,v0=ti[x],zi[y]
                if k<0:
                    H[u,v0]=2*coef*(fixed if l==0 else L-fixed)/L
                else:
                    if l: H[u,v0]=2*coef
                    vi.append(u);vj.append(v0);vk.append(k);vv.append(2*coef*(1 if l==0 else -1))
    vi,vj,vk,vv=map(np.array,(vi,vj,vk,vv))
    nK=len(init)
    touched=(H!=0).any(0); touched[vj]=True
    J=np.flatnonzero(touched)
    vj=np.searchsorted(J,vj); H=H[:,J]
    dinv=1/d[Z[J]]

    blocks=[]
    for a,b in product(range(2),repeat=2):
        blocks.append(np.array([i for i,x in enumerate(T)
                                if (int(x&15).bit_count()%2,int(x>>4).bit_count()%2)==(a,b)]))
    groups=defaultdict(list)
    for block in blocks:
        for i in block:
            for j in block[block>i]:
                x,y=map(int,(T[i],T[j]))
                if (x^y).bit_count()<=4:
                    groups[x&y,x^y].append((i,j))
    ei=[];ej=[];ek=[];ev=[];nE=0
    for (base,mask),pairs in sorted(groups.items()):
        full=len(pairs)==1<<(mask.bit_count()-1)
        for i,j in pairs[int(full):]:
            ei.append(i);ej.append(j);ek.append(nE);ev.append(1)
            if full:
                u,v=pairs[0]
                ei.append(u);ej.append(v);ek.append(nE);ev.append(-1)
            nE+=1
    ei,ej,ek,ev=map(np.array,(ei,ej,ek,ev))

    def obj(z,tau):
        h=H.copy(); h[vi,vj]+=vv*z[vk]
        hd=h*dinv
        C=(hd@h.T)/den
        e=np.bincount(ei*N+ej,ev*z[nK:][ek],minlength=N*N).reshape(N,N)
        C+=e+e.T
        eig=[]; vec=[]
        for b in blocks:
            vals,V=eigh(C[np.ix_(b,b)],check_finite=False)
            eig.extend(vals);vec.append(V)
        eig=np.array(eig)
        if tau==0: return eig.max()
        lz=logsumexp(eig/tau)
        weights=np.exp(eig/tau-lz)
        P=np.zeros_like(C)
        offset=0
        for b,V in zip(blocks,vec):
            P[np.ix_(b,b)]=(V*weights[offset:offset+len(b)])@V.T
            offset+=len(b)
        g=(2/den)*(P@hd)
        return lz*tau,np.r_[np.bincount(vk,vv*g[vi,vj],minlength=nK),
                             np.bincount(ek,2*ev*P[ei,ej],minlength=nE)]
    z=np.r_[init,np.zeros(nE)]
    for tau in (.02,.004,.0008):
        sol=minimize(obj,z,args=(tau,),method="L-BFGS-B",jac=True,
                     bounds=[(-1.,2.)]*nK+[(-.5,.5)]*nE,
                     options={"maxiter":400,"ftol":2e-13,"gtol":2e-8,"maxcor":12})
        z=sol.x
        if obj(z,0)<.48: break
    zz=np.rint(z*L).astype(np.int64)
    print("id",rid,"exact split/E certificate: lengths",nK,nE,"denominator",L,
          "zlib+b85 little-endian int16",
          base64.b85encode(zlib.compress(zz.astype("<i2").tobytes(),9)).decode(),flush=True)

    def sparse(entries):
        x,y,v=zip(*entries)
        A=coo_matrix((np.array(v,dtype=np.int64),(x,y)),shape=(len(ix),len(ix))).tocsr()
        A=A+A.T
        A.eliminate_zeros()
        return A

    ke=[]
    for pairs,coef,k,fixed in faces:
        u=int(zz[k]) if k>=0 else fixed
        for (x,y),v in zip(pairs,(u,L-u)):
            if v: ke.append((x,y,2*coef*v))
    K=sparse(ke)
    assert K[T][:,T].nnz==0
    h=K[T][:,Z]
    assert np.array_equal(h[:,J].toarray(),np.rint(H*L).astype(np.int64)
                          +coo_matrix((vv*zz[vk],(vi,vj)),shape=H.shape).toarray())

    # Complete the optimized tight-tight correction to an exact product
    # identity E: the sum on opposite diagonals of each face must be zero.
    ett=np.zeros((N,N),dtype=np.int64)
    np.add.at(ett,(ei,ej),ev*zz[nK:][ek])
    ee=[]
    for (base,mask),pairs in sorted(groups.items()):
        total=0
        for i,j in pairs:
            val=int(ett[i,j])
            if val: ee.append((int(T[i]),int(T[j]),val))
            total+=val
        if not total: continue
        others=[]
        s=mask
        while s:
            if s>(mask^s):
                x,y=base^s,base^(mask^s)
                typ=int(d[x]>0)+int(d[y]>0)
                if typ: others.append((typ,x,y))
            s=(s-1)&mask
        assert others
        highest=max(k for k,x,y in others)
        use=[(x,y) for k,x,y in others if k==highest]
        a,r=divmod(-total,len(use))
        for j,(x,y) in enumerate(use):
            val=a+int(j<r)
            if val: ee.append((x,y,val))
            total+=val
        assert total==0
    E=sparse(ee)
    identity=defaultdict(int)
    for x,y,val in ee: identity[x&y,x^y]+=val
    assert not any(identity.values())
    assert np.array_equal(E[T][:,T].toarray(),ett+ett.T)
    e=E[T][:,Z]
    rk=np.asarray(abs(K[Z][:,Z]).sum(1)).ravel()
    re=np.asarray(abs(E[Z][:,Z]).sum(1)).ravel()

    # With real product spinors the unnormalized score is the expectation
    # of den I-D+t K/L+t² den E/L. After dividing tight coordinates by t
    # in the Schur test, the off-diagonal block is (h+t den e)/L.
    # Throughout [0,1/q] the loose denominator is bounded BELOW by the
    # fixed diagonal d-rk/(qL)-den re/(q²L), by diagonal dominance.
    # The resulting block pencil is affine in t: its two endpoints suffice.
    def test(q):
        P=16384
        D=q*q*L*d[Z]-q*rk-den*re
        if min(D)<=0: return False,[]
        inv=(P*q*q*L+D-1)//D
        assert np.all(inv*D>=P*q*q*L)
        scale=den*(q*L)**2*P
        logs=[]
        for end in (0,1):
            g=q*h+end*den*e
            assert int(abs(g).sum(1).max())*int(abs(g).max())*int(inv.max())<2**63
            gram=(g.multiply(inv).tocsr()@g.T).toarray()
            num=gram.astype(object)+(ett+ett.T).astype(object)*(scale//L)
            A=499*scale*np.eye(N,dtype=object)-1000*num
            unit=1000*scale
            af=A.astype(float)/unit
            margin=float(np.linalg.eigvalsh(af)[0])
            logs.append(round(margin,9))
            if margin<=0: return False,logs
            # Floating Cholesky only proposes an integer Gram witness.
            # Strict diagonal dominance of the EXACT residual proves PD.
            D0=1<<25
            chol=np.rint(D0*np.linalg.cholesky(af-margin*.5*np.eye(N))).astype(np.int64)
            assert N*int(abs(chol).max())**2 < 2**63
            residual=A*(D0*D0)-(chol@chol.T).astype(object)*unit
            slack=2*residual.diagonal()-abs(residual).sum(1)
            if min(slack)<=0: return False,logs
        return True,logs

    for q in (128,144,160,192,256,384,512,768,1024):
        ok,logs=test(q)
        print("id",rid,"q",q,"endpoint margin estimates",logs,"exact PD at both",ok,flush=True)
        if ok:
            # 1+(499/1000)t² <= sqrt(1+t²) for 0<=t<=1/q.
            assert 2*499*1000*q*q+499**2 <= 1000**2*q*q
            print("id",rid,"uniform exact bound F(t)/beta <= 1+(499/1000)t^2",
                  "for 0 <= t <= 1/"+str(q),flush=True)
            return
    print("id",rid,"no uniform certificate obtained",flush=True)

run(15,6,[5,9,10,11,17])
run(25,10,[4,5,9,10,11,13,15,18])
```
