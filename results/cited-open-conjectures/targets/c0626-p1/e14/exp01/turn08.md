```python
from itertools import product
from functools import lru_cache
from collections import Counter
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Condition the enumerator on an actual nonconstant direction u. Each
# projective direction modulo <1,u> gives an entire pencil v,v+u,v-u.
# If a 15-split is absent, its count is zero for EVERY admissible vector
# of subset sizes in the three u-layers, not just for their sum.
P=[(a,b,30-a-b) for a in range(11) for b in range(a,(30-a)//2+1)
   if (b-a)%3==(30-2*a-b)%3==0]
ix={p:i for i,p in enumerate(P)}
def comps(n):
    return [(n-b-c,b,c) for b in range(n+1) for c in range(n-b+1)]
def rot(x,k):
    return tuple(x[(j-k)%3] for j in range(3))

@lru_cache(None)
def char(x):
    # All coefficients of prod(1+t*omega^j)^x[j] in Z[omega].
    n=sum(x)
    u=np.zeros(n+1,np.int64); w=u.copy(); u[0]=1
    for j,k in enumerate(x):
        for _ in range(k):
            a,b=((u,w),(-w,u-w),(w-u,-u))[j]
            U,W=u.copy(),w.copy()
            U[1:]+=a[:-1]; W[1:]+=b[:-1]
            u,w=U,W
    return np.stack((u,w),axis=-1)

@lru_cache(None)
def layout(p):
    choices=[comps(n) for n in p]
    # An affine function of u can shift the symbols independently in
    # any two nonempty layers; canonicalize rotations in two of them.
    for j in [j for j,n in enumerate(p) if n][-2:]:
        choices[j]=[x for x in choices[j] if x==min(rot(x,t) for t in range(3))]
    rows=np.array(list(product(*choices)),dtype=np.int16)
    rows=rows[((rows[:,:,1]+2*rows[:,:,2]).sum(axis=1)%3)==0]
    dirs=[]
    for s in range(3):
        collapsed=sum(np.roll(rows[:,j,:],s*j,axis=1) for j in range(3))
        hist=np.sort(collapsed,axis=1)
        lookup=np.zeros((31,31),dtype=np.int16)
        for i,(a,b,c) in enumerate(P): lookup[a,b]=i
        dirs.append(lookup[hist[:,0],hist[:,1]])
    dirs=np.stack(dirs,axis=1)
    live=np.all(dirs!=0,axis=1)
    rows,dirs=rows[live],dirs[live]
    tables=[]
    for j,n in enumerate(p):
        tab=np.zeros((n+1,n+1,n+1,2),dtype=np.int64)
        for x in comps(n):
            tab[x[0],x[1]]=char(x)
        tables.append(tab[rows[:,j,0],rows[:,j,1]])
    def coef(t):
        u,w=1,0
        for T,k in zip(tables,t):
            s,z=T[:,k,0],T[:,k,1]
            u,w=u*s-w*z,u*z+w*s-w*z
        return 2*u-w
    names=[]; base=[]; stack=[]
    def add(name,v,col):
        names.append(name);base.append(v);stack.append(col)
    for j,n in enumerate(p):
        if n>=2:
            a,b,c=rows[:,j,:].T.astype(np.int64)
            # trace of sum over ordered unequal indices omega^(v_i-v_k)
            add(('pair',j),n*(n-1),2*(a*a+b*b+c*c-a*b-b*c-c*a-n))
        if n>=3:
            t=tuple(3*int(j==h) for h in range(3))
            add(('triple',j),comb(n,3),coef(t))
    if min(p)>0:
        add(('cross',),p[0]*p[1]*p[2],coef((1,1,1)))
    for a in range(p[0]+1):
        for b in range(p[1]+1):
            c=15-a-b
            t=(a,b,c)
            # Complement equations coincide because ALL projective words
            # have symbol sum zero. Keep just one of each complementary pair.
            if not (0<=c<=p[2] and (b+2*c)%3==0
                    and t<=tuple(n-i for n,i in zip(p,t))):continue
            add(('target',)+t,comb(p[0],a)*comb(p[1],b)*comb(p[2],c),coef(t))
    return dirs,names,np.array(base,np.int64),np.stack(stack)

def constraint_matrix(p,partition,d):
    dirs,names,base,stack=layout(p)
    q=3**(d-1); H=q//2
    raw=H*stack+base[:,None]
    u=sum(m*(m-1) for m in partition)
    w=sum(comb(m,3) for m in partition)
    v=[]
    for key,rhs in [('pair',u),('triple',w)]:
        ids=[j for j,name in enumerate(names) if name[0]==key]
        if rhs==0:
            v.extend(raw[ids])
        else:
            v.append(raw[ids].sum(axis=0)-q*rhs)
    v.extend(raw[j] for j,name in enumerate(names) if name[0] in ('target','cross'))
    return dirs,np.stack(v)

def impossible(D):
    if not D.shape[1]:return True
    D=D[np.any(D!=0,axis=1)]
    if not len(D):return False
    if np.any(np.min(D,axis=1)>0) or np.any(np.max(D,axis=1)<0):return True
    scale=np.maximum(1,np.abs(D).max(axis=1))
    # A strict separating hyperplane is a proof; exact-check it on every
    # column. Merely failing to find one says nothing about integer points.
    F=(D/scale[:,None]).T
    r=linprog(np.r_[np.zeros(len(D)),-1],A_ub=np.c_[-F,np.ones(len(F))],
              b_ub=np.zeros(len(F)),bounds=[(-1,1)]*len(D)+[(None,None)],
              method="highs")
    if not r.success or r.fun>=-1.e-9:return False
    z=[round(10**32*y/int(k)) for y,k in zip(r.x[:-1],scale)]
    chk=sum(int(a)*row.astype(object) for a,row in zip(z,D) if a)
    return min(chk)>0

start=monotonic()
for d in (7,6):
    for part in [(1,)*30,(1,)*20+(2,)*5,(1,)*19+(11,)]:
        data={j:constraint_matrix(p,part,d) for j,p in enumerate(P) if j}
        live=set(data)
        rounds=[]
        while live:
            flags=np.array([i in live for i in range(len(P))])
            gone=[]
            for j in sorted(live):
                dirs,D=data[j]
                ok=np.all(flags[dirs],axis=1)
                if impossible(D[:,ok]):gone.append(j)
            if not gone:break
            live.difference_update(gone);rounds.append(gone)
        print("rank",d,"partition",dict(Counter(part)),"pencil exclusions by round",
              [[P[i] for i in g] for g in rounds],"live",len(live),
              "elapsed",round(monotonic()-start,1),flush=True)
        if monotonic()-start>252:raise SystemExit
```
