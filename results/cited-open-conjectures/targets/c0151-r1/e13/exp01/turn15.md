```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

from collections import Counter
from itertools import combinations
from math import isqrt
from time import monotonic
import numpy as np
from scipy.optimize import linprog, minimize
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

# Standalone replay: start with ALL 2^17 orientations and use only
# rotations of (4,4,3,3,3). No earlier survivor list or LP result is input.
n, full = 17, 2**17-1
eye = np.eye(n, dtype=np.int64)
def placements(lengths):
    block = np.repeat(range(5), lengths)
    near = lambda i,j: min(j-i,17-j+i) <= 2
    cross = [(i,j) for i,j in combinations(range(n),2)
             if near(i,j) and block[i] != block[j]]
    inside = [(i,j) for i,j in combinations(range(n),2)
              if not near(i,j) and block[i] == block[j]]
    assert (len(cross),len(inside)) == (15,2)
    return [([((i+s)%n,(j+s)%n) for i,j in cross],
             [((i+s)%n,(j+s)%n) for i,j in inside]) for s in range(n)]
adjacent = placements((4,4,3,3,3))
separated = placements((4,3,4,3,3))
C = np.array([[eye[i]+eye[j] for i,j in cc] for cc,aa in adjacent])[:,:,:16]
A = np.array([[eye[i]+eye[j] for i,j in aa] for cc,aa in adjacent])[:,:,:16]

# Unit of log is base 2. G/P upper-bounds log(13/3);
# L[k]/P upper-bounds log(k). U[j]/P upper-bounds log(1+2^(-j/4)).
P,S,grid,T = 4096,2048,4,65
G = ((13**P-1)//3**P).bit_length()
L = np.array([0]+[(j**P-1).bit_length() for j in range(1,S+1)])
U = []
for j in range(T):
    target = 1 << (160-j)
    y = isqrt(isqrt(target))
    y += int(y**4 < target)
    assert (y-1)**4 < target <= y**4
    U.append((((1<<40)+y)**P-1).bit_length()-40*P)
U = np.array(U)
assert 3**P*2**G >= 13**P and U[0] == P and L[S] == 11*P
stats = Counter()

def ray(H,r):
    scale = np.maximum(1,np.abs(H).max(axis=1)).astype(float)
    g = linprog(r/scale, A_eq=np.vstack(((H/scale[:,None]).T,np.ones(len(r)))),
                b_eq=[0]*16+[1], bounds=(0,None),method="highs")
    if not g.success or g.fun >= -1e-12:
        return None
    for tol in (1e-9,1e-13,0):
        ids = np.flatnonzero(g.x>tol)
        M = DomainMatrix.from_Matrix(Matrix(H[ids].T.tolist()))
        for y in M.nullspace().to_Matrix().tolist():
            z = np.array([int(t) for t in y],dtype=object)
            if max(z)<=0:
                z=-z
            if min(z)>=0 and z@r[ids]<0 and all(z@H[ids]==0):
                stats["exact Farkas leaves"]+=1
                return ids[z!=0]
    return None

root = (0,T)
pp = np.arange(n)
def prove(mask):
    b = (mask>>pp)&1
    V = C-A[pp,b,None,:]
    d = A[pp,b]-A[pp,1-b]
    def visit(bands,h0):
        stats["nodes"]+=1
        lo,hi = np.array(bands).T
        ff = np.flatnonzero(hi<T)
        den = np.where(hi<T,hi-lo,1)
        slope = np.where(hi<T,U[np.minimum(hi,T-1)]-U[lo],0)
        intercept = den*U[lo]-lo*slope
        cg = grid*slope[:,None]*d/(P*den[:,None])
        cb = (G+intercept/den)/P
        lin = grid*np.vstack((-d,d[ff]))
        rhs = np.r_[-lo,hi[ff]]
        tags = list(pp)+list(ff)
        cache = [None,None]
        def eval_(x):
            if cache[0] is None or not np.array_equal(cache[0],x):
                h=x[:-1]
                raw=V@h; mx=raw.max(axis=1)
                prob=np.exp2(raw-mx[:,None]); tot=prob.sum(axis=1)
                prob/=tot[:,None]
                val=mx+np.log2(tot)-cb-cg@h
                gr=np.einsum("pq,pqi->pi",prob,V)-cg
                cache[0]=x.copy()
                cache[1]=(np.r_[x[-1]-val,x[-1]+(rhs-lin@h)/grid],
                          np.column_stack((-np.vstack((gr,lin/grid)),np.ones(n+len(lin)))))
            return cache[1]
        opt=minimize(lambda x:x[-1],np.r_[h0,1.],jac=lambda x:np.r_[np.zeros(16),1.],
                     constraints={"type":"ineq","fun":lambda x:eval_(x)[0],
                                  "jac":lambda x:eval_(x)[1]},
                     bounds=[(-140,140)]*16+[(None,None)],method="SLSQP",
                     options={"maxiter":100,"ftol":5e-11})
        h=opt.x[:-1]; hhs=[lin]; rrs=[rhs]
        for it in range(32):
            raw=V@h; mx=raw.max(axis=1)
            prob=np.exp2(raw-mx[:,None]); tot=prob.sum(axis=1)
            lg=mx+np.log2(tot)
            prob*=S/tot[:,None]
            k=prob.astype(np.int64)
            order=np.argsort(k-prob,axis=1)
            k[pp[:,None],order]+=(np.arange(15)[None,:]<(S-k.sum(axis=1))[:,None])
            assert (k>=0).all() and (k.sum(axis=1)==S).all()
            # Weighted AM-GM gives the entropy lower tangent. A secant
            # upper-bounds convex log(1+2^-t) on each finite band; on
            # the unbounded tail use the value at its left endpoint.
            ent=S*11*P-(k*L[k]).sum(axis=1)
            hhs.append(P*den[:,None]*np.einsum("pq,pqi->pi",k,V)-S*grid*slope[:,None]*d)
            rrs.append(S*(G*den+intercept)-den*ent)
            H=np.vstack(hhs); r=np.concatenate(rrs)
            g=np.maximum(1,np.gcd(np.gcd.reduce(np.abs(H),axis=1),np.abs(r)))
            H=H//g[:,None]; r=r//g
            if it or opt.x[-1]>1e-8:
                ids=ray(H,r)
                if ids is not None:
                    labels=tags+list(pp)*(it+1)
                    return {(int(labels[q]),bands[labels[q]]) for q in ids}
            t=d@h
            if (lg-cb-cg@h).max()<2e-4 and (lin@h-rhs).max()<8e-4:
                gap=np.where((lo+1<hi)&(lo<T-1),lg-G/P-np.logaddexp2(0,-t),-1e10)
                p=int(np.argmax(gap))
                if gap[p]<1e-7:
                    return None
                a,bnd=bands[p]
                cut=min(T-1,bnd-1,max(a+1,int(round(grid*t[p]))))
                if bands[p]==root:
                    cut=min(20,max(6,cut))
                assert a<cut<bnd
                children=((a,cut),(cut,bnd))
                if grid*t[p]>cut:
                    children=children[::-1]
                union=set()
                for new in children:
                    res=visit(bands[:p]+(new,)+bands[p+1:],h)
                    if res is None or (p,new) not in res:
                        return res
                    union|=res-{(p,new)}
                return union|{(p,bands[p])}
            norm=np.maximum(1,np.abs(H).max(axis=1))
            reg=np.column_stack((np.vstack((np.eye(16),-np.eye(16))),-np.ones(32)))
            lp=linprog([0]*16+[1],
                       A_ub=np.vstack((np.column_stack((H/norm[:,None],np.zeros(len(r)))),reg)),
                       b_ub=np.r_[r/norm,np.zeros(32)],bounds=(None,None),method="highs")
            if not lp.success:
                return None
            h=lp.x[:16]
        return None
    return visit((root,)*n,np.zeros(16))

def rot(x,k):
    return ((x<<k)&full)|(x>>(17-k))
def rev(x):
    return int(format(int(x),"017b")[::-1],2)
# Reversal exchanges the two long blocks, hence reverses every orienting bit.
masks=np.arange(1<<n,dtype=np.int32)
seen=set(); reps=[]
for m in range(1<<n):
    if m not in seen:
        reps.append(m)
        seen.update(rot(z,k) for z in (m,full^rev(m)) for k in range(n))
assert len(reps)==3856
live=np.ones(len(masks),dtype=bool)
start=monotonic()
for m in sorted(reps,key=lambda m:(abs(2*m.bit_count()-17),m)):
    if not live[m]:
        continue
    if monotonic()-start>242:
        break
    cert=prove(m)
    if cert is None:
        stats["inconclusive calls"]+=1
        continue
    assert all(band==root for p,band in cert)
    u=sum(1<<p for p,band in cert); v=u&m
    for a,b in ((u,v),(rev(u),rev(u^v))):
        for k in range(n):
            live &= ((masks&rot(a,k))!=rot(b,k))
    stats["verified orientation conflicts"]+=1
print("standalone adjacent-block proof:",dict(stats),"orientations excluded",
      len(live)-int(live.sum()),"of",len(live),"remaining reps",
      [m for m in reps if live[m]][:100],"elapsed",round(monotonic()-start,1),flush=True)

# Find a small positive integer example distinguishing the two placement types.
v=np.array([0,.91551,.59405,0,.74997,0,0,1,0,.59921,.79745,0,.96313,.66499,0,.62833,.88014])
def scores(w,forms):
    return [3*sum(w[i]*w[j] for i,j in c)-13*sum(w[i]*w[j] for i,j in a)
            for c,a in forms]
for floor in (0,1):
    for scale in range(1,151):
        w=[max(floor,round(float(x)*scale)) for x in v]
        s=scores(w,separated)
        if max(s)<0:
            a=scores(w,adjacent)
            print("cell minimum",floor,"cells",w,"separated maximum",max(s),
                  "adjacent maximum",max(a),"at start",a.index(max(a)))
            break
w=[int(i in (0,3,6,9,12)) for i in range(17)]
print("five-clique boundary max score",max(scores(w,adjacent)+scores(w,separated)),
      "uniform unnormalized scores",set(scores([1]*17,adjacent)+scores([1]*17,separated)))
```
