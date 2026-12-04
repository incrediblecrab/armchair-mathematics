```python
from collections import defaultdict, Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Seek independently checkable short arithmetic obstructions, without SAT.
# If a matching pair has an accepting singleton, fix its partner to zero:
# the restricted instance has (h+1,p-1,t), and retains the same budgets.
# Repeat; the origin budget guarantees at most three singletons overall.
# We may therefore check only instances in which all pair singletons reject.
rs = list(map(Fraction,("1/3","1/2","2/3","1","3/2","2","3")))
profiles = [(h,(19-3*t)//2-h,t) for t in (1,3,5)
            for h in range(min(3,(19-3*t)//2),-1,-1)]
def signatures(h,t):
    return [s for s in combinations_with_replacement(range(4),t)
            if sum(s)+h<=3]

def orbits(h,p,s,R):
    # A group's type is (size, number of its accepting singleton inputs).
    # Code 4*i+j records selected bits among its i-class and j-class,
    # respectively accepting and rejecting at the singleton layer.
    ty = [(1,1)]*h+[(2,0)]*p+[(3,k) for k in s]
    runs = []
    for i,T in enumerate(ty):
        if not i or T!=ty[i-1]:
            runs.append([])
        runs[-1].append(i)
    def canon(x):
        return tuple(v for G in runs for v in sorted(x[i] for i in G))
    zero=(0,)*len(ty)
    xs=[zero]; ids={zero:0}; stars=[]; edges={}
    for v,x in enumerate(xs):
        wt=sum(a//4+a%4 for a in x)
        N=Counter()
        for i,((k,b),a) in enumerate(zip(ty,x)):
            u,j=divmod(a,4)
            for step,m in ((4,b-u),(1,k-b-j),(-4,u),(-1,j)):
                if not m or (step>0 and wt==R):
                    continue
                y=canon(x[:i]+(a+step,)+x[i+1:])
                if y not in ids:
                    ids[y]=len(xs); xs.append(y)
                w=ids[y]
                N[w,step>0]+=m
                key=min(v,w),max(v,w)
                if key not in edges:
                    edges[key]=len(edges)
        stars.append(list((w,up,m,edges[min(v,w),max(v,w)])
                          for (w,up),m in N.items()))
    fix={0:0}
    for v,x in enumerate(xs[1:],1):
        nz=[i for i,a in enumerate(x) if a]
        if len(nz)==1:
            i=nz[0]; a=x[i]
            wt=a//4+a%4
            if wt==1:
                fix[v]=int(a==4)
            elif wt==2 and ty[i][0]>=2:
                fix[v]=1
    return stars,len(edges),fix

def trial(O,r):
    stars,E,fix=O; V=len(stars)
    p,q=r.numerator,r.denominator
    # z_v=P[label=1], J_e=P[both ends=1] under random group permutation.
    # Every actual labeling induces this LP, not necessarily conversely.
    # Reject costs sum m*w*(z_neighbor-J); accept costs sum m*w*(z_v-J).
    ai=[];aj=[];av=[];rhs=[]
    def row(terms,b):
        i=len(rhs);rhs.append(b)
        for j,c in terms:
            ai.append(i);aj.append(j);av.append(c)
    for v,N in enumerate(stars):
        reject=[(v,3*q)]; accept=[(v,-3*p)]
        for w,up,m,e in N:
            W=m*(q if up else p)
            reject.extend(((w,W),(V+e,-W)))
            accept.extend(((v,W),(V+e,-W)))
            row([(V+e,1),(v,-1)],0)
        row(reject,3*q); row(accept,0)
    A=coo_matrix((np.array(av,dtype=np.int64),(ai,aj)),
                 shape=(len(rhs),V+E)).tocsr()
    b=np.array(rhs,dtype=np.int64)
    lo=np.zeros(V+E,dtype=np.int64);hi=lo+1
    for v,B in fix.items():
        lo[v]=hi[v]=B
    # One common artificial relaxation variable, only to get dual rays.
    from scipy.sparse import hstack,csr_matrix
    Q=hstack((A,csr_matrix(-np.ones((len(b),1)))),format='csr')
    res=linprog(np.r_[np.zeros(V+E),1.],A_ub=Q,b_ub=b,
                bounds=[*zip(lo,hi),(0,None)],method="highs")
    assert res.success,res.message
    if res.fun<1e-8:
        return None
    for scale in (10**4,10**6,10**8):
        y=np.maximum(0,np.rint(-scale*res.ineqlin.marginals)).astype(np.int64)
        c=A.T@y
        # Exact separation: min_box y(Ax-b)>0. Check safely in Python ints.
        lb=sum(int(z)*int(l if z>=0 else u) for z,l,u in zip(c,lo,hi))
        lb-=sum(int(yi)*int(bi) for yi,bi in zip(y,b))
        if lb>0:
            return (int(np.count_nonzero(y)),lb,scale)
    return "rounding"

deadline=monotonic()+250
pending={(h,p,s,r) for h,p,t in profiles for s in signatures(h,t) for r in rs}
print("normalized signature/ratio cases",len(pending),flush=True)
for R in (3,4,5,6):
    before=len(pending); eliminated=0; worst=0
    for h,p,t in profiles:
        if monotonic()>deadline: break
        for s in signatures(h,t):
            todo=[r for r in rs if (h,p,s,r) in pending]
            if not todo: continue
            O=orbits(h,p,s,R)
            for r in todo:
                if monotonic()>deadline: break
                cert=trial(O,r)
                if isinstance(cert,tuple):
                    pending.remove((h,p,s,r)); eliminated+=1
                    worst=max(worst,cert[0])
    print("radius",R,"integer-certified contradictions",eliminated,
          "largest certificate support",worst,"pending",len(pending),flush=True)
    if not pending or monotonic()>deadline: break
print("pending by (t,r):",
      sorted((t,str(r),k) for (t,r),k in Counter(
          (len(s),r) for h,p,s,r in pending).items()),flush=True)
```
