```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import time
from itertools import combinations
from collections import Counter
import numpy as np
from scipy.optimize import linprog

hs = """
1b5bdbbfbfd3f1 1b7acfbfb7d7f4 1bbdf3bfb7cff8 1bdadfbfafd7f0 1bdbf7e6ef73cc 1bfedfbfa7c7f0 1dbcbfe77fbbf0 1dfce75fdfeaf8 1f7cdfbfcfb3f0 1fbbeb9d7fabe8 1fd7dfafafd3f0 2bdbd7abff9bf0 357bf3bfafd7f8 3779d79fdfebf8 377bdfaf9f67d5 377bdfafafd3f0 3797dfa7bfdbf4 3dfe76dedf5ff0 3ed3dfbfafd3f0 3f995ebfbfdbf0 3fdb5ebfafd3f0 3fdbd7aa7d9ff0 5af6dfbfafd7f0 5af7f7e7afd73c 5b6ff37fafd7b8 5fc7bf3fafd3f0 66febb6f7fbbf0 66fff2eedfafb8 6fcf7eeedf63d1 72b7def6df4fd8 7677db7f77cbd8 767adeff6fd3f0 767bbb7f5fb3f0 767bbb7f779bf0 775b7afef71ff0 776b9fbfb7d3f0 777b1fbfb7d3f0 77b7addedf1ff0 7b8d76feffd3f0 7baf7e6f5fabf0 7baf7e775f9bf0 7cd57ef6ff9bf0 7ce7bf6f6fb3f0 7ce7bf776fb3e8 7cf67efe9f67f0 7cf67efee767cc 7cf73f776fb3e8 7d4d7ef6ffabe8 7d6e7efeaf57f0 7d6e7efeaf67e8 7d6f7eeed767d4
1bbdebdfb7cff8 1bbdf7d7dfdbf0 1bbdf7efd7e3f0 1bbdf7efe7e3f0 1bbeefd7dfdbf0 1bbefbcfefebb8 1bfed79fdfdbf0 1f79efdfd7e3f0 1f7cdfbf9fe3f0 1f7dcfdfd7e3f0 1fd7dfaf9fe3f0 357be7d7dfdbf8 377bdfaf57afd6 377bdfaf9fe3f0 3797df8fdfebf4 37b3efdfd7e3f0 3cd5dfcfefebf8 3cf7d79fdfdbf0 3cfabfcfefebb8 3cfe9f9fdfdbf0 3eb5dfbf9fe3f0 3fbd5ebf9fe3f0 5a7befd7dfdbf0 5a7bfbcfefebb8 5a7edfb7dfdbf0 5a7efb6fefebb8 5af6f3f7f7f33c 5af6f76fefebb8 5fc7bf3f9fe3f0 767abf7f5fe3f0 77587efeffe3f0 7763dfbfb7e3f0
""".split()
assert len(set(hs)) == len(hs) == 83
n=11; full=(1<<n)-1; q=64; unit=q**4
bits=((np.arange(1<<n)[:,None]>>np.arange(n))&1).astype(np.int64)
pairs=list(combinations(range(n),2))
I=np.eye(n,dtype=np.int64); J=np.ones(n,np.int64)
def om(a):
    w=[0]*(1<<n)
    for s in range(1,len(w)):
        b=s&-s;t=s^b
        w[s]=max(w[t],1+w[t&a[b.bit_length()-1]])
    return np.array(w)
def partition(w):
    return np.any(((w<=1)&(w[::-1]<=3))|((w<=2)&(w[::-1]<=2)))

class Template:
    def __init__(self,h):
        a=[0]*n
        for e,(i,j) in enumerate(pairs):
            if int(h,16)>>e&1:a[i]|=1<<j;a[j]|=1<<i
        self.A=A=np.array([[(v>>j)&1 for j in range(n)] for v in a],np.int64)
        w=om(a);assert w[-1]==4 and not partition(w)
        self.M=M=np.zeros_like(A)
        for i,j in pairs:
            if A[i,j]:
                a[i]^=1<<j;a[j]^=1<<i
                M[i,j]=M[j,i]=int(partition(om(a)))
                a[i]^=1<<j;a[j]^=1<<i
        # A graph without a mandatory join already has a budget partition.
        # All other joins may be absent independently in every residual.
        self.root=self.fit(np.ones((n,n))/n**2,90)
        self.clip=[unit*(8*(np.outer(J-I[i],A[i])+np.outer(A[i],J-I[i]))-9)
                   for i in range(n)]
        self.tang=[]
        for i in range(n):
            for a,b in ((0,1),(1,8),(1,4)):
                self.tang.append(16*(b-a)**2*A[i]-9*b*b*I[i]-9*b*(b-2*a)*J)
        self.tang=np.array(self.tang)
        self.best=(-1,None)
    def fit(self,W,steps=45):
        A,M=self.A,self.M
        rho=max(.001,2*np.sqrt(np.mean(W*W)))
        p=rho/(rho+2*W)
        Z=np.zeros((n,n)); U=Z.copy()
        for _ in range(steps):
            z=p*(Z-U);z1=z+p-1
            T=np.where(M,z1,np.where(A,np.minimum(z,np.maximum(z1,-.5)),z))
            ev,V=np.linalg.eigh(T+U)
            Z=(V*np.maximum(ev,0))@V.T;U+=T-Z
        H=np.rint(q*V*np.sqrt(np.maximum(ev,0))).astype(np.int64)
        K=H@H.T
        out=[]
        for fix in (False,True):
            K0=K.copy()
            if fix:
                j=np.diag_indices(n)
                K0[j]=np.maximum(K0[j],3*q*q//4)
            assert np.max(abs(K0))+q*q<50000
            present=(K0+q*q*A)**2
            out.append(16*np.where(M,present,np.maximum(present,K0*K0))-9*unit)
        return out

    def cell(self,l,u,inherited,useclip,rounds):
        C=l+bits*(u-l)
        N=C.sum(1)
        if useclip and np.any((self.tang@C.T).max(1)<=0):
            return True,[],None,"tangent"
        # For R with a negative diagonal entry, replace that term by its
        # affine tangent at the midpoint. The resulting majorant is convex
        # in each coordinate separately, so its maximum is at a corner.
        # At every corner the tangent penalty is the SAME integer below.
        # Thus a successful certificate is for the entire real box.
        rows=[]; matrices=[]; seen=set()
        def add(R):
            key=R.tobytes()
            if key in seen:return
            seen.add(key)
            assert 5*int(N.max())**2*int(np.max(abs(R)))<2**62
            upper=4*np.sum((C@R)*C,axis=1)+int(np.maximum(0,-np.diag(R))@((u-l)**2))
            rows.append(upper);matrices.append(R)
        for R in self.root+inherited:add(R)
        if useclip:
            for R in self.clip:add(R)
        z=l+u; z=z/z.sum()
        for R in self.fit(np.outer(z,z)):add(R)
        denom=64.*unit*N**2
        keep=[];dist=None
        for it in range(rounds):
            Q=np.array(rows)
            single=np.flatnonzero(Q.max(1)<=0)
            if len(single):return True,[],None,"single"
            G=Q/denom
            # The column player is a distribution on box corners. LP is
            # only an oracle; verify the row player's mixture in integers.
            ix=np.array([int(G.mean(0).argmax())])
            for _ in range(32):
                lp=linprog(np.r_[np.zeros(len(G)),1.],A_ub=np.c_[G[:,ix].T,-np.ones(len(ix))],
                    b_ub=np.zeros(len(ix)),A_eq=[np.r_[np.ones(len(G)),0]],b_eq=[1.],
                    bounds=[(0,None)]*len(G)+[(None,None)],method="highs-ds")
                assert lp.success,lp.message
                alpha=np.maximum(0,lp.x[:-1])
                score=alpha@G;worst=int(score.argmax())
                if score[worst]<=1e-10:
                    weights=np.rint(alpha*(1<<40)).astype(np.int64)
                    supp=np.flatnonzero(weights)
                    if len(supp) and max(weights[supp].astype(object)@Q[supp].astype(object))<=0:
                        return True,[],None,"mixture"
                if worst in ix or score[worst]<=lp.x[-1]+1e-8:break
                ix=np.r_[ix,worst]
            d0=np.maximum(0,-lp.ineqlin.marginals)
            # If the last iteration added a column, it has no multiplier yet.
            cx=C[ix[:len(d0)]]/N[ix[:len(d0)],None]
            W=(cx.T*d0)@cx
            dist=(cx,d0)
            keep=[matrices[i] for i in np.flatnonzero(alpha>1e-7)
                  if not any(np.array_equal(matrices[i],r) for r in self.clip)]
            if it+1==rounds:break
            old=len(rows)
            for R in self.fit(W):add(R)
            if len(rows)==old:break
        return False,keep,dist,"pending"

    def run(self,ratio,useclip,limit,deadline):
        # Homogeneity: the union represented by this *one* starting box is
        # exactly all positive vectors with max(w)/min(w)<=ratio up to scale.
        l=8*J;u=8*ratio*J
        stack=[(l,u,[])];nnode=0;why=Counter()
        while stack and nnode<limit and time.monotonic()<deadline:
            l,u,inh=stack.pop();nnode+=1
            ok,keep,dist,kind=self.cell(l,u,inh,useclip,5 if nnode==1 else 3)
            why[kind]+=1
            if ok:continue
            if max(u-l)<=1:
                stack.append((l,u,keep));break
            cx,p=dist
            vari=np.maximum(0,p@(cx**2)-(p@cx)**2)
            crit=np.where(u-l>=2,(u-l)/(u+l)*(0.001+vari),-1)
            j=int(np.argmax(crit)); k=int((l[j]+u[j])//2)
            l2=l.copy();l2[j]=k;u2=u.copy();u2[j]=k
            stack.extend([(l2,u,keep),(l,u2,keep)])
        return not stack,nnode,dict(why)

start=time.monotonic()
objs={h:Template(h) for h in hs}
assert time.monotonic()-start<100
proven={h:0 for h in hs}; clipped={h:0 for h in hs}
# First get common certified coverage, then use a larger ratio only where
# the preceding one closed. Plain PSD results exclude all points, not just
# maximizers. Clip-assisted results have only the latter interpretation.
for k,lim in ((2,7),(4,15),(8,15),(16,15),(32,15)):
    attempted=0;good=0;other=0;counts=Counter();miss=[]
    for h in hs:
        if time.monotonic()-start>242:break
        if k>2 and max(proven[h],clipped[h])<k//2:continue
        attempted+=1
        ok,nodes,stats=objs[h].run(k,False,lim,min(start+250,time.monotonic()+3))
        counts["plain_nodes"]+=nodes
        if ok:proven[h]=k;good+=1;continue
        ok,nodes,stats=objs[h].run(k,True,lim,min(start+253,time.monotonic()+3))
        counts["clip_nodes"]+=nodes
        if ok:clipped[h]=k;other+=1
        else:miss.append(h)
    print("ratio",k,"attempted",attempted,"plain whole boxes",good,
          "additional clipped whole boxes",other,"nodes",dict(counts),
          "unclosed",miss,"elapsed",round(time.monotonic()-start,1),flush=True)
    if attempted==0 or time.monotonic()-start>242:break
print("certified ratio histogram, ALL points:",sorted(Counter(proven.values()).items()))
print("certified ratio histogram, full-support violating maximizers:",
      sorted(Counter(max(proven[h],clipped[h]) for h in hs).items()))
print("masks at weakest coverage:",
      [h for h in hs if max(proven[h],clipped[h])==min(max(proven[t],clipped[t]) for t in hs)])
```
