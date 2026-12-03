```python
import itertools as it, math, time
from collections import deque
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Cover the entire affine metric parameter space, not just trial metrics.
# For the nine main axes, the four-cross-edge envelope gives squared lengths
# a,b,1,1,1,1,1-(a+b)/4,(a+b)/4,(a+b)/4 with 0<=a<=b<=1.
# For the optional sixteen median/altitude axes use just the diameter bound.
# Lower-bound by actual point incidences; no completeness of samples needed.
E=list(it.combinations(range(4),2)); S4=list(it.permutations(range(4)))
G=[g for g in S4 if set(g[:2])=={0,1}]
D=48
F={}
for s in (1,2,3):
    rep={}
    for q in it.combinations(range(1,D),4):
        if sum(q)!=s*D: continue
        z=[2*(q[i]+q[j]) for i,j in E]
        if all(x%D for x in z): rep[tuple(x//D for x in z)]=q
    F[s]=np.array([p for q in rep.values() for p in it.permutations(q)])

def price(t,key,n):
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

def model(n,extra):
    X=np.vstack([q for s in (1,2,3)
        for a,b,c in it.product(range(n-s+1),repeat=3)
        if (d:=n-s-a-b-c)>=0 and a>=b and c>=d
        for Y in [F[s]+D*np.array([a,b,c,d])]
        for q in [Y[(Y[:,0]>Y[:,1])&(Y[:,2]>Y[:,3])]] if len(q)])
    weights=[]; labels=[]; cols=[]
    for t,v in enumerate([(1,-1,0,0),(1,1,-1,-1),(-2,1,1,0),(-3,1,1,1)]):
        if t>=2 and not extra: break
        seen=set()
        def axis(g):
            z=np.zeros(4,dtype=int); z[list(g)]=v
            return min(tuple(z),tuple(-z))
        for perm in S4:
            if axis(perm) in seen: continue
            group={}
            for h in G:
                g=tuple(h[i] for i in perm)
                group.setdefault(axis(g),[]).append(g)
            seen.update(group)
            entries=[]; pairs=[]
            for gs in group.values():
                keys=[]
                for g in gs:
                    a,b,c,d=(X[:,i] for i in g)
                    u,z=[(c,d),(a-b,c-d),(d,b-c),(b-c,c-d)][t]
                    i,f=np.divmod(u,D); j,r=np.divmod(z,D)
                    k=[2*(2*(f+r)//D)+(f>r),2*(f>r)+(f+r>D),0,(f+r>D).astype(int)][t]
                    keys.append(((i+n)*(2*n+1)+j+n)*8+k)
                can=np.min(keys,axis=0); entries.append(can)
                for k in keys: pairs.append(np.unique((k<<32)+can))
            both=np.unique(np.concatenate(pairs))
            raw,can=both>>32,both%(1<<32)
            assert len(np.unique(raw))==len(raw)
            keys,idx=np.unique(can,return_inverse=True)
            w=np.bincount(idx,weights=[price(t,int(k),n) for k in raw]).astype(int)*len(group)
            assert sum(w)==24*n*n*len(group)
            cols.extend(len(weights)+np.searchsorted(keys,k) for k in entries)
            weights.extend(w)
            pair=set(perm[:2])
            label=(0 if pair=={0,1} else 1 if pair=={2,3} else 2) if t==0 else (
                    (3 if pair in ({0,1},{2,3}) else 4) if t==1 else 2)
            labels.extend([label]*len(w))
    inc=np.unique(np.sort(np.stack(cols,axis=1),axis=1),axis=0)
    A=sparse.coo_matrix((np.ones(inc.size,dtype=np.int64),
             (np.repeat(np.arange(len(inc)),inc.shape[1]),inc.ravel())),
             shape=(len(inc),len(weights))).tocsr()
    return A,np.array(weights),np.array(labels)

N=128; M=128; YS=2**24
def search(n,extra,seconds):
    start=time.monotonic(); A,w,lab=model(n,extra); AT=A.T.tocsr()
    target=12*n*n*M
    rng=np.random.default_rng(8149)
    rows=rng.choice(A.shape[0],min(1000,A.shape[0]),replace=False)
    certs=[]; calls=0
    def check(q):
        nonlocal rows,calls
        if any(np.all(c<=q) for c in certs): return True
        cost=w*q[lab]
        for j in range(7):
            calls+=1
            r=linprog(cost,A_ub=-A[rows],b_ub=-np.ones(len(rows)),bounds=(0,None),
                      method="highs",options={"time_limit":5})
            if not r.success: return False
            y=np.zeros(A.shape[0],dtype=np.int64)
            y[rows]=np.floor(np.maximum(-r.ineqlin.marginals,0)*(1-1e-8)*YS).astype(np.int64)
            if y.sum()>(target-1)*YS:
                load=AT@y
                need=np.zeros(5,dtype=int)
                np.maximum.at(need,lab,(load+w*YS-1)//(w*YS))
                if np.all(need<=q):
                    assert y.min()>=0 and np.all(load<=w*need[lab]*YS)
                    certs.append(need)
                    return True
            bad=np.flatnonzero(A@r.x<1-1e-7)
            if not len(bad): return False
            rows=np.union1d(rows,rng.choice(bad,min(850,len(bad)),replace=False))
        return False
    todo=deque([(0,N,0,N)])
    leaves=[]; stuck=None
    while todo and time.monotonic()-start<seconds:
        l,h,L,H=todo.popleft(); L=max(l,L); h=min(h,H)
        if l>h or L>H: continue
        caps=[4*h,4*H,4*N,4*N-l-L,h+H]
        q=np.array([min(16*M,math.isqrt(4*N*M*M//max(1,z))) for z in caps])
        if check(q):
            leaves.append((l,h,L,H)); continue
        if max(h-l,H-L)<=1:
            stuck=(l,h,L,H); break
        if h-l>=H-L:
            m=(h+l)//2; todo.extend([(l,m,L,H),(m,h,L,H)])
        else:
            m=(H+L)//2; todo.extend([(l,h,L,m),(l,h,m,H)])
    print(n,"axes",25 if extra else 9,"exact leaves",len(leaves),"pending",len(todo),
          "finest unresolved",stuck,"certs",[x.tolist() for x in certs],
          "LP calls",calls,"seconds",round(time.monotonic()-start,1),flush=True)

for n,extra,budget in [(8,False,16),(10,False,22),(12,False,32),(8,True,23),
                       (10,True,28),(16,False,38),(12,True,26)]:
    search(n,extra,budget)
```
