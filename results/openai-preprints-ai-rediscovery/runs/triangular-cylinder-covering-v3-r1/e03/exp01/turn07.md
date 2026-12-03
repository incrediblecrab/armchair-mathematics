```python
import itertools as it, math, time
from collections import deque, Counter
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Reduce ALL diameter-one affine metrics to two 3-parameter families.
# If the unit edges fail to span, increase Q by t*v*v^T where v annihilates
# their span. Stop at the first new unit edge. All axis lengths increase
# weakly and the unit-edge rank increases strictly. At rank three, unit
# edges contain a spanning tree, either a star or a path up to relabeling.
E=list(it.combinations(range(4),2)); S4=list(it.permutations(range(4)))
T=[(1,-1,0,0),(1,1,-1,-1),(-2,1,1,0),(-3,1,1,1)]
den=[1,2,2,3]; axes=[]; seen=set()
def unsigned(v): return min(tuple(v),tuple(-x for x in v))
for typ,t in enumerate(T):
    for g in S4:
        v=[0]*4
        for i,j in enumerate(g): v[j]=t[i]
        k=unsigned(v)
        if k not in seen:
            seen.add(k); axes.append((typ,g,k))
lookup={k:i for i,(_,_,k) in enumerate(axes)}
permax=np.array([[lookup[unsigned([k[i] for i in p])] for _,_,k in axes] for p in S4])
coef=np.array([[-k[i]*k[j] for i,j in E] for _,_,k in axes])
div=np.array([den[t]**2 for t,_,_ in axes])
assert len(axes)==25

D=48; F={}
for s in (1,2,3):
    reps={}
    for q in it.combinations(range(1,D),4):
        if sum(q)!=s*D: continue
        a=[2*(q[i]+q[j]) for i,j in E]
        if all(z%D for z in a): reps[tuple(z//D for z in a)]=q
    assert len(reps)==(4 if s==2 else 2)
    F[s]=np.array([p for q in reps.values() for p in it.permutations(q)])
def wt(t,key,n):
    i,j=divmod(key//8,2*n+1); i-=n; j-=n; k=key%8
    if t==0: return 3 if k//2 in (0,3) else 9
    if t==1: return 3
    a=(2*i,2*j); b=(2*i+2,2*j); c=(2*i+2,2*j+2); d=(2*i,2*j+2)
    poly=[a,b,c,d] if t==2 else ([b,c,d] if k else [a,b,d])
    for h,l in ([(1,1),(1,-1)] if t==2 else [(-2,-1),(1,-1),(1,2)]):
        new=[]
        for x,y in zip(poly,poly[1:]+poly[:1]):
            u,v=[2*n-h*z[0]-l*z[1] for z in (x,y)]
            if u>=0: new.append(x)
            if u*v<0:
                nums=[u*y[i]-v*x[i] for i in (0,1)]
                assert all(z%(u-v)==0 for z in nums)
                new.append(tuple(z//(u-v) for z in nums))
        poly=new
    return (3 if t==2 else 2)*abs(sum(x[0]*y[1]-x[1]*y[0]
                                for x,y in zip(poly,poly[1:]+poly[:1])))
def model(n):
    X=np.vstack([F[s]+D*np.array([a,b,c,n-s-a-b-c]) for s in (1,2,3)
                 for a,b,c in it.product(range(n-s+1),repeat=3) if a+b+c<=n-s])
    W=[]; axis=[]; cols=[]
    for ax,(t,g,_) in enumerate(axes):
        a,b,c,d=(X[:,i] for i in g)
        u,v=[(c,d),(a-b,c-d),(d,b-c),(b-c,c-d)][t]
        i,f=np.divmod(u,D); j,h=np.divmod(v,D)
        k=[2*(2*(f+h)//D)+(f>h),2*(f>h)+(f+h>D),0,(f+h>D).astype(int)][t]
        keys,inv=np.unique(((i+n)*(2*n+1)+j+n)*8+k,return_inverse=True)
        w=[wt(t,int(key),n) for key in keys]
        assert min(w)>0 and sum(w)==24*n*n
        cols.append(len(W)+inv); W.extend(w); axis.extend([ax]*len(w))
    inc=np.unique(np.stack(cols,axis=1),axis=0)
    A=sparse.coo_matrix((np.ones(inc.size,dtype=np.int64),
                        (np.repeat(np.arange(len(inc)),25),inc.ravel())),
                       shape=(len(inc),len(W))).tocsr()
    return A,np.array(W),np.array(axis)

N=256; M=128; SY=2**22
start=time.monotonic()
for n in (4,6,8,10):
    A,w,ax=model(n); AT=A.T.tocsr(); neg=-A
    rhs=-np.ones(A.shape[0]); target=12*n*n*M
    certs=np.empty((0,25),dtype=int); failed=set()
    count=Counter()
    def check(q):
        global certs
        if np.any(np.all(certs<=q,axis=1)):
            count["reuse"]+=1; return True
        key=tuple(q)
        if key in failed: return False
        costs=w*q[ax]
        r=linprog(costs,A_ub=neg,b_ub=rhs,bounds=(0,None),method="highs",
                  options={"time_limit":25})
        count["LP"]+=1
        if not r.success:
            print("LP stopped:",r.message,flush=True); return False
        # The surrogate cost of an INTEGRAL tile selection is an integer.
        # Prove its LP lower bound is strictly greater than target-1
        # by an integer-only check on a rounded dual. No rational LP needed.
        y=np.floor(np.maximum(-r.ineqlin.marginals,0)*(1-1e-9)*SY).astype(np.int64)
        if y.sum()>(target-1)*SY:
            load=AT@y
            req=np.zeros(25,dtype=int)
            np.maximum.at(req,ax,(load+w*SY-1)//(w*SY))
            if np.all(req<=q):
                assert min(y)>=0 and np.all(load<=w*req[ax]*SY)
                certs=np.unique(np.vstack([certs,req[permax]]),axis=0)
                count["new"]+=1; return True
        failed.add(key); return False

    print("mesh",n,A.shape,flush=True)
    for name,tree,ordered in [("star",[(0,1),(0,2),(0,3)],[(0,1),(1,2)]),
                              ("path",[(0,1),(1,2),(2,3)],[(0,2)])]:
        free=[j for j,e in enumerate(E) if e not in tree]
        queue=deque([((0,0,0),(N,N,N),0)])
        hits=[]; maxdepth=0; done=0
        while queue and time.monotonic()-start<180:
            l,h,dep=queue.popleft()
            l=list(l); h=list(h)
            for i,j in ordered: l[j]=max(l[j],l[i])
            for i,j in reversed(ordered): h[i]=min(h[i],h[j])
            if any(a>b for a,b in zip(l,h)): continue
            lo=np.full(6,N); hi=lo.copy()
            lo[free]=l; hi[free]=h
            z=np.minimum(N*div,np.maximum(coef,0)@hi+np.minimum(coef,0)@lo)
            if min(z)<=0: continue
            q=np.array([min(8*M,math.isqrt(int(M*M*N*d)//int(b))) for d,b in zip(div,z)])
            maxdepth=max(dep,maxdepth)
            if check(q): done+=1; continue
            i=int(np.argmax(np.array(h)-l)); mid=(h[i]+l[i])//2
            if h[i]-l[i]<=1:
                hits.append((l,h)); break
            h1=h.copy(); h1[i]=mid
            l2=l.copy(); l2[i]=mid
            queue.append((tuple(l),tuple(h1),dep+1))
            queue.append((tuple(l2),tuple(h),dep+1))
        print(name,"exactly pruned leaves",done,"remaining",len(queue),
              "depth",maxdepth,"unresolved finest box",hits[:1],dict(count),
              "sec",round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>=180: break
    if time.monotonic()-start>=180: break
```
