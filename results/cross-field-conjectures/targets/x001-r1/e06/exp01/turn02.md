```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import time
from fractions import Fraction as F
from math import cos, pi, lcm
import numpy as np
from scipy import sparse
from scipy.linalg import qr
from scipy.optimize import linprog

# Trace the actual projection, not the meridian outer approximation.
# A prototype column represents its entire dihedral orbit with total weight 1.
ts = [F(1,8), F(1,4), F(1,2), F(3,4), F(7,8)]
def hr(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)

def setup(k):
    q = k//2
    n = 1+q+k
    N = 1 << (n-1)
    bits = 1 << np.arange(n-1)
    S = np.column_stack((np.ones(N,int), 2*((np.arange(N)[:,None] & bits)>0)-1))
    eq = np.column_stack((S[:,1:1+q], -S[:,1:1+q]))
    off = S[:,1+q:]
    def transform(d,e):
        j = (d+e*np.arange(k)) % k
        return np.column_stack((S[:,0], eq[:,j[:q]], off[:,j]))
    canon = np.arange(N)
    for d in range(k):
        for e in (-1,1):
            canon = np.minimum(canon, (transform(d,e)[:,1:]>0) @ bits)
    _, oi, sizes = np.unique(canon, return_inverse=True, return_counts=True)
    cats = []
    for phase in (-1,0,1):
        if phase==-1:
            raw = np.column_stack((np.full(N,k),np.zeros((N,q),int),
                                   np.tile(off.sum(axis=1)[:,None],(1,k))))
            den = k
        else:
            raw = S+transform(phase,-1)
            den = 2
        L, key = np.unique(raw,axis=0,return_inverse=True)
        rank = np.linalg.matrix_rank(L)
        idx = np.sort(qr(L,mode="economic",pivoting=True)[2][:rank])
        L = L[:,idx]
        counts = sparse.coo_matrix((np.ones(N,int),(oi,key)),
                                   shape=(len(sizes),len(L))).tocsr()
        D = sparse.diags(1/sizes) @ counts
        B = sparse.csr_matrix(L/den)
        eye = sparse.eye(len(L),format="csr")
        block = sparse.bmat([[B,-eye],[-B,-eye]],format="csr")
        budget = sparse.hstack((sparse.csr_matrix((len(sizes),rank)),D),format="csr")
        cats.append((idx,L,den,counts,block,budget))
    rings = [(F(0),-1)]+[(t,p) for t in ts+[F(1)] for p in (0,1)]
    blocks = [cats[p+1] for t,p in rings]
    G = sparse.vstack((sparse.block_diag([c[4] for c in blocks],format="csr"),
                       sparse.hstack([c[5] for c in blocks],format="csr")),format="csr")
    b = np.r_[np.zeros(G.shape[0]-len(sizes)),np.ones(len(sizes))]
    # z>=0 is already implied by both sign inequalities.
    print("LP",k,"Alice sign orbits",len(sizes),"shape",G.shape,flush=True)
    return sizes,rings,blocks,G,b

def trace(k,t,setup_data):
    sizes,rings,blocks,G,b = setup_data
    q=k//2
    h,r=hr(t)
    heights=[F(1)]+[F(0)]*q+[h]*k
    radii=[F(0)]+[F(1)]*q+[r]*k
    angles=[0]+list(range(q))+list(range(k))
    A=[]; BB=[]; offsets=[]; total=0
    for (tb,p),(idx,L,den,counts,block,budget) in zip(rings,blocks):
        z,v=hr(tb)
        offsets.append(total)
        total+=len(idx)+len(L)
        for i in idx:
            A.append(heights[i]*z)
            j=(2*angles[i]-p)%(2*k)
            j=min(j,2*k-j)
            sign=1 if j<=q else -1
            j=min(j,k-j)
            BB.append([sign*radii[i]*v if d==j else F(0) for d in range(q)])
    C=np.zeros((2,total))
    I=np.concatenate([np.arange(o,o+len(c[0])) for o,c in zip(offsets,blocks)])
    cc=np.cos(np.arange(q)*pi/k)
    C[0,I]=[float(a) for a in A]
    C[1,I]=np.asarray(BB,float)@cc
    def support(w):
        res=linprog(-(w@C),A_ub=G,b_ub=b,bounds=(None,None),method="highs",
                    options={"time_limit":40.0})
        if not res.success:
            raise RuntimeError(res.message)
        f=[F(float(x)).limit_denominator(100000) for x in res.x[I]]
        den0=lcm(*(x.denominator for x in f))
        if den0.bit_length()>51:
            raise ArithmeticError("could not recover small rational prototype columns")
        z=np.array([int(x*den0) for x in f],dtype=object)
        scores=np.zeros(len(sizes),dtype=object)
        pos=0
        for idx,L,den,D,_,_ in blocks:
            vv=np.abs(L.astype(object) @ z[pos:pos+len(idx)])
            # (2k)*|orbit|*den0 times the contribution to the classical score
            coo=D.tocoo()
            np.add.at(scores,coo.row,coo.data.astype(object)*vv[coo.col]*(2*k//den))
            pos+=len(idx)
        beta=max(F(int(a),2*k*int(s)*den0) for a,s in zip(scores,sizes))
        assert beta==1,(beta,res.fun)
        a=sum(x*y for x,y in zip(A,f))
        bs=tuple(sum(row[d]*y for row,y in zip(BB,f)) for d in range(q))
        point=np.array([float(a),np.dot(cc,list(map(float,bs)))])
        assert abs(point@w+res.fun)<1e-7
        return point,(a,bs)
    P=(np.array([0.,2**.5]),(F(0),tuple(F(2) if i==k//4 else F(0) for i in range(q))))
    Q=(np.array([1.,0.]),(F(1),(F(0),)*q))
    pending=[(P,Q)]; vertices=[P,Q]; edges=0
    while pending:
        p0,q0=pending.pop()
        dx,dy=q0[0]-p0[0]
        w=np.array([-dy,dx]); w/=np.linalg.norm(w)
        x=support(w)
        if (x[0]-p0[0])@w>2e-8:
            vertices.append(x)
            pending.extend([(x,q0),(p0,x)])
        else:
            edges+=1
    print("k,t",k,t,"support edges",edges,
          "exact feasible (A, coefficients of B on cos(j*pi/k)):",
          [(str(a),tuple(map(str,bs))) for _,(a,bs) in
           sorted(vertices,key=lambda x:x[0][0])],flush=True)

start=time.monotonic()
for k in (4,8):
    data=setup(k)
    for t in (ts if k==4 else [ts[-1],*ts[:-1]]):
        if time.monotonic()-start>235:
            print("stopping before sandbox time limit",flush=True)
            break
        try:
            trace(k,t,data)
        except (RuntimeError,ArithmeticError) as err:
            print("incomplete trace",k,t,str(err),flush=True)
            break
```
