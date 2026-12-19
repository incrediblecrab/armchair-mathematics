```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import time
from itertools import combinations
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# At a violating full-support maximizer let C=D_x^(-1/2) B_+ D_x^(-1/2)
# for the ACTUAL adjacency E. Q=2E*C-C*C (entrywise) satisfies Qx=F1:
# both (B B_+)ii and (B_+^2)ii equal x_i F. Also Cii >= F/g > 3/4.
# Thus every test set T has sum_{i in T}(Qx)i > (9/16)|T|.
# Decompose x into its uniform superlevel sets S. In the rectangle T x S
# only I=T intersect S is a square on which we need a PSD correction:
# outside I x I, Qij <= Eij <= Aij. This gives linear, not quadratic,
# necessary inequalities in the superlevel probabilities. All orderings
# sharing the same four largest types can be tested in one cell.

hs = """
357bf3bfafd7f8 3779d79fdfebf8 3797dfa7bfdbf4 3dfe76dedf5ff0 3ed3dfbfafd3f0 3fdb5ebfafd3f0 5af6dfbfafd7f0 5af7f7e7afd73c 5b6ff37fafd7b8 5fc7bf3fafd3f0 66febb6f7fbbf0 66fff2eedfafb8 6fcf7eeedf63d1 7677db7f77cbd8 767bbb7f779bf0 775b7afef71ff0 776b9fbfb7d3f0 777b1fbfb7d3f0 77b7addedf1ff0 7baf7e6f5fabf0 7baf7e775f9bf0 7cd57ef6ff9bf0 7ce7bf6f6fb3f0 7ce7bf776fb3e8 7cf67efe9f67f0 7cf67efee767cc 7cf73f776fb3e8 7d4d7ef6ffabe8 7d6e7efeaf57f0 7d6e7efeaf67e8 7d6f7eeed767d4
3797df8fdfebf4 37b3efdfd7e3f0 3cd5dfcfefebf8 3cf7d79fdfdbf0 3cfabfcfefebb8 3cfe9f9fdfdbf0 3eb5dfbf9fe3f0 3fbd5ebf9fe3f0 5a7befd7dfdbf0 5a7bfbcfefebb8 5a7edfb7dfdbf0 5a7efb6fefebb8 5af6f3f7f7f33c 5af6f76fefebb8 5fc7bf3f9fe3f0 767abf7f5fe3f0 77587efeffe3f0 7763dfbfb7e3f0
""".split()
n=11; full=(1<<n)-1; q=64; unit=q**4
ids=np.arange(full+1); V=((ids[:,None]>>np.arange(n))&1).astype(np.int64)
sz=V.sum(1); fours=np.flatnonzero(sz==4)
I=np.eye(n,dtype=np.int64); J=np.ones(n,dtype=np.int64)
pairs=list(combinations(range(n),2))
def omega(a):
    w=[0]*(1<<n)
    for s in range(1,len(w)):
        b=s&-s;t=s^b
        w[s]=max(w[t],1+w[t&a[b.bit_length()-1]])
    return np.array(w)
def partition(w):
    return np.any(((w<=1)&(w[::-1]<=3))|((w<=2)&(w[::-1]<=2)))

class Test:
    def __init__(self,h):
        a=[0]*n
        for e,(i,j) in enumerate(pairs):
            if int(h,16)>>e&1:
                a[i]|=1<<j;a[j]|=1<<i
        self.A=A=np.array([[(v>>j)&1 for j in range(n)] for v in a],np.int64)
        self.w=w=omega(a)
        assert w[-1]==4 and not partition(w)
        M=np.zeros_like(A)
        for i,j in pairs:
            if A[i,j]:
                a[i]^=1<<j;a[j]^=1<<i
                M[i,j]=M[j,i]=int(partition(omega(a)))
                a[i]^=1<<j;a[j]^=1<<i
        self.deg=V@A
        self.inside=(self.deg*V).sum(1)
        self.loss=np.zeros(full+1,np.int64)
        for s in range(1,full+1):
            u=np.flatnonzero(V[s])
            E=A[np.ix_(u,u)]; m=M[np.ix_(u,u)]
            # Maximize sum Qij on the core subject to C PSD, Cii>=3/4.
            # For ANY integer H, adding 2<K,C> >=0 and completing the
            # squares gives this upper bound, including optional deletions.
            def ub(K):
                r=np.where(m,(q*q*E+K)**2,np.maximum((q*q*E+K)**2,K*K))
                return int(r.sum()-np.sum(np.maximum(3*q*q//4-np.diag(K),0)**2))
            ev,U=np.linalg.eigh(E.astype(float))
            H=np.rint(q*U*np.sqrt(np.maximum(-ev,0))).astype(np.int64)
            best=min(ub(H@H.T),ub(np.zeros_like(E)))
            # Proximal oracle for the diagonal-constrained robust bound.
            # On the diagonal the objective is k²-(3/4-k)_+².
            K=H@H.T/(q*q); Y=np.zeros_like(K)
            diag=np.diag_indices(len(u))
            for _ in range(18):
                p=K-Y
                T=np.where(m,(p-E)/2,np.where(E,np.minimum(p/2,np.maximum((p-1)/2,-.5)),p/2))
                T[diag]=np.where(p[diag]<1.5,p[diag]-.75,p[diag]/2)
                ev,U=np.linalg.eigh(T+Y)
                K=(U*np.maximum(ev,0))@U.T;Y+=T-K
            H=np.rint(q*U*np.sqrt(np.maximum(ev,0))).astype(np.int64)
            best=min(best,ub(H@H.T))
            if s!=full:
                # The supplied smaller-support budgets; floor is NOT valid
                # on a real objective, so round the rational UPPER bound up.
                num=(int(w[s])-1)**2*int(sz[s])**2*unit
                den=int(w[s])**2
                best=min(best,(num+den-1)//den)
            self.loss[s]=self.inside[s]*unit-best
        T=ids[1:]
        self.rect=(
            unit*(self.deg[T]@V[1:].T)-
            self.loss[T[:,None]&T[None,:]]-
            (9*unit//16)*sz[T,None]*sz[None,1:]
        )
        P=[*(J-4*I)]
        for i in range(n):
            for b,c in ((0,1),(1,16),(1,8),(3,16),(1,4)):
                P.append(16*(c-b)**2*A[i]-9*c*c*I[i]-9*c*(c-2*b)*J)
        self.tangent=np.array(P)@V[1:].T
        self.proofs=[];self.numerical=[]

    def cell(self,anchors,cap=40):
        good=np.ones(full+1,bool);good[0]=False
        for a in anchors:
            good &= ((ids&a)==ids)|((ids&a)==a)
        s=ids[good]
        # Variables are level increments, nonnegative. They can be normalized
        # by sum(increments)=1 here because every condition is homogeneous.
        R=np.vstack([self.tangent[:,s-1],self.rect[:,s-1]])
        scale=np.maximum(1,np.max(abs(R),axis=1)); f=R/scale[:,None]
        # Rectangle rows are strict under violation. Tangents are strict too.
        # An integer conic combination <=0 therefore suffices even at equality.
        used=np.zeros(len(R),bool);used[:len(self.tangent)]=True
        offset=len(self.tangent)
        used[offset+np.flatnonzero((sz[1:]<=1)|(ids[1:]==full))]=True
        for it in range(cap):
            ix=np.flatnonzero(used)
            lp=linprog(np.r_[np.zeros(len(s)),-1.],
                 A_ub=np.c_[-f[ix],np.ones(len(ix))],b_ub=np.zeros(len(ix)),
                 A_eq=[np.r_[np.ones(len(s)),0]],b_eq=[1.],
                 bounds=[(0,None)]*len(s)+[(None,None)],method="highs-ds")
            assert lp.success,lp.message
            v=lp.x[:-1]; t=lp.x[-1]
            if t<1e-9:
                y=np.maximum(0,-lp.ineqlin.marginals)
                pos=y>1e-13; ix1=ix[pos]
                for power in (44,52):
                    z=np.rint((1<<power)*y[pos]/scale[ix1]).astype(np.int64)
                    c=z.astype(object)@R[ix1].astype(object)
                    if any(z) and max(c)<=0:
                        self.proofs.append((anchors,len(ix1),int(max(c)),power))
                        return True,None
            val=f@v
            cand=np.flatnonzero((~used)&(val<t-1e-9))
            if not len(cand):break
            used[cand[np.argsort(val[cand])[:20]]]=True
        # If the row LP survives it has not produced a graph counterexample.
        # Find unsupported comparabilities to branch on: a true superlevel
        # distribution has all of its positive-mass sets nested.
        mass=v*sz[s];mass/=mass.sum()
        self.numerical.append(t)
        return False,(s,mass)

start=time.monotonic();done=[];records=[]
for idx in (0,3,17,31,34,48,1,2,4,5,6,7,8,9):
    if time.monotonic()-start>228:break
    h=hs[idx];o=Test(h)
    tally=Counter();fail=[]
    for a0 in fours:
        if time.monotonic()-start>245:break
        a=int(a0); ok,res=o.cell((a,))
        tally[(int(o.w[a]),ok)]+=1
        if not ok:fail.append((a,res))
    print("top-four cell census",h,sorted(tally.items()),"of 330;",
          "example exact dual (anchors,terms,largest integer coefficient,power)",
          o.proofs[:1],"unclosed examples",[a for a,_ in fail[:8]],
          "elapsed",round(time.monotonic()-start,1),flush=True)
    tested=sum(tally.values()); remaining=[]
    # Exhaustively refine at most the first eight unresolved four-sets using
    # either its first two or its first seven types. All choices of the new
    # superlevel anchor must close. Do not equate heuristic margins to proofs.
    for a,res in fail[:8]:
        if time.monotonic()-start>250:break
        ss,mass=res
        ks=(2,3,5,6,7,8)
        k=max(ks,key=lambda k:float(mass[sz[ss]==k].sum())/
              max(1,sum((int(b)&a) in (a,int(b)) for b in ids[sz==k]))**.5)
        children=[int(b) for b in ids[sz==k] if (int(b)&a) in (a,int(b))]
        nc=0
        for b in children:
            if time.monotonic()-start>256:break
            ok,_=o.cell((a,b));nc+=ok
        remaining.append((a,k,nc,len(children)))
    gained=sum(c==d for _,_,c,d in remaining)
    count=tested-len(fail)+gained
    if count==330:done.append(h)
    print("refined",h,remaining,"certified top-four cells",count,"/330",
          "max surviving LP margin, not F",max(o.numerical,default=None),flush=True)
    records.append((h,count,tested))
print("records",records,"new complete templates",done,"cumulative",34+len(done),"/83")
```
