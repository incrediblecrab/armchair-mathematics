```python
from itertools import combinations as C, combinations_with_replacement as CR
from functools import lru_cache
from collections import Counter, deque
import numpy as np, time, os
from threadpoolctl import threadpool_limits
threadpool_limits(1)

def lr(a,b,c,cap=4):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    pos={p:k for k,p in enumerate(cells)}
    edges=[(pos.get((i-1,j),-1),pos.get((i,j+1),-1)) for i,j in cells]
    u=[0]*len(b); w=[-1]*(len(cells)+1)
    def dfs(k,lim):
        if k==len(cells): return 1
        up,rt=edges[k]; n=0
        for v in range(w[up]+1,w[rt]+1 if rt>=0 else len(b)):
            if u[v]==b[v] or (v and u[v]>=u[v-1]): continue
            u[v]+=1; w[k]=v; n+=dfs(k+1,lim-n); u[v]-=1
            if n==lim: break
        return n
    return dfs(0,cap)

H=[]
for r in range(1,7):
    sub=list(C(range(7),r))
    sh={u:tuple((v-i) for i,v in reversed(list(enumerate(u)))) for u in sub}
    val={u:tuple(7*sum(v<j for v in u)-r*j for j in range(1,7)) for u in sub}
    H.append(np.array([val[i]+val[j]+val[tuple(6-v for v in h[::-1])] for i in sub for j in sub for h in sub
                       if sum(sh[h])==sum(sh[i])+sum(sh[j]) and lr(sh[i],sh[j],sh[h],2)==1]))
def setup(t):
    ids=np.array([i for i in range(18) if t[i//6]>>(i%6)&1]); k=len(ids); forms=[]
    for hh in H:
        A=hh[:,ids]
        if np.any(~A.any(axis=1)): return ids,None
        A=np.unique(A[np.any(A<0,axis=1)],axis=0)
        A=A[np.argsort(A.sum(axis=1),kind="stable")]
        keep=np.empty_like(A); m=0
        for row in A:
            if m and np.any(np.all(keep[:m]<=row,axis=1)): continue
            keep[m]=row; m+=1
        forms.extend(keep[:m])
    F=np.array(forms); F=np.unique(F//np.gcd.reduce(abs(F),axis=1)[:,None],axis=0)
    return ids,np.vstack((np.eye(k,dtype=int),F[np.argsort(F.sum(axis=1),kind="stable")]))
def indices(b):
    while b:
        m=b&-b; yield m.bit_length()-1; b-=m
def rays(F):
    k=F.shape[1]; V=np.eye(k,dtype=np.int64); M=[(1<<k)-1-(1<<j) for j in range(k)]
    for j in range(k,len(F)):
        h=V@F[j]; pos=np.flatnonzero(h>0).tolist(); neg=np.flatnonzero(h<0).tolist()
        zeros=np.flatnonzero(h==0).tolist()
        if not neg:
            for a in zeros: M[a]|=1<<j
            continue
        occ=[0]*j
        for a,z in enumerate(M):
            for f in indices(z): occ[f]|=1<<a
        new=[]; nz=[]; seen={}
        for a in pos:
            for b in neg:
                z=M[a]&M[b]
                if z.bit_count()<k-2: continue
                if z not in seen:
                    g=(1<<len(M))-1
                    for f in indices(z):
                        g &= occ[f]
                        if g.bit_count()==2: break
                    seen[z]=g.bit_count()==2
                if not seen[z]: continue
                v=V[b]*int(h[a])-V[a]*int(h[b]); v//=np.gcd.reduce(v)
                new.append(v); nz.append(z|(1<<j))
        for a in zeros: M[a]|=1<<j
        V=np.array([V[a] for a in pos+zeros]+new,dtype=np.int64).reshape(-1,k)
        M=[M[a] for a in pos+zeros]+nz
        if not len(V): break
        assert np.max(V)<10**6
    return V
def maximal(sets):
    out=[]
    for z in sorted(set(sets),key=int.bit_count,reverse=True):
        if z and not any((y&z)==z for y in out): out.append(z)
    return out
def triang(V,F):
    k=V.shape[1]
    Z=maximal(sum(1<<int(i) for i in np.flatnonzero(row==0)) for row in F@V.T)
    @lru_cache(None)
    def children(R): return maximal((z&R) for z in Z if not z&(R&-R))
    def pull(R,d,prefix):
        if R.bit_count()==d:
            yield prefix+tuple(indices(R)); return
        a=R&-R
        for f in children(R):
            assert f.bit_count()>=d-1
            yield from pull(f,d-1,prefix+(a.bit_length()-1,))
    return len(Z),pull((1<<len(V))-1,k,())

def abc(ids,g):
    v=[0]*18
    for j,x in zip(ids,g): v[j]=int(x)
    a,b,c=[tuple(sum(v[i+j:i+6]) for j in range(7)) for i in (0,6,12)]
    q,r=divmod(sum(a+b+c),7); assert not r
    return a,b,tuple(q-x for x in c[::-1])
def check(t):
    ids,F=setup(t); k=len(ids); J=ids%6+1
    if F is None: return None
    V=rays(F)
    if not len(V) or np.any(F@V.sum(axis=0)==0): return None
    V*=np.where((V@J)%7==0,1,7)[:,None]
    V=V[np.lexsort((-np.count_nonzero(F@V.T==0,axis=0),V.sum(axis=1)))]
    nf,it=triang(V,F)
    # Use only true facets for translation tests.
    A=F@V.T
    z=[sum(1<<int(i) for i in np.flatnonzero(row==0)) for row in A]
    F=F[[z.index(mask) for mask in maximal(z)]]
    B=np.eye(k,dtype=np.int64); B[0,:]=(-pow(int(J[0]),-1,7)*J)%7; B[0,0]=7
    target=V.sum(axis=0); reps=[]; hist=Counter()
    from itertools import islice
    E=np.eye(k,dtype=np.int64)
    while batch:=list(islice(it,1024)):
        R=V[np.array(batch)].transpose(0,2,1)
        q=np.abs(np.rint(np.linalg.det(R)).astype(np.int64))
        assert np.all((q>0)&(q<10**7)&(q%7==0))
        T=np.rint(q[:,None,None]*np.linalg.inv(R)).astype(np.int64)
        assert np.all(T@R==q[:,None,None]*E) and np.max(np.abs(T))<10**7
        signs=T@target
        lead=np.take_along_axis(T,np.argmax(T!=0,axis=2)[:,:,None],axis=2)[:,:,0]
        op=(signs>0)|((signs==0)&(lead>0))
        reps.extend((R@op[:,:,None])[:,:,0].tolist())
        hist.update((q//7).tolist())
        for i in np.flatnonzero(q!=7):
            den=int(q[i]); gen={tuple(r) for r in (T[i]@B%den).T if np.any(r)}
            zero=(0,)*k; group={zero}; queue=deque([zero])
            while queue:
                u=queue.popleft()
                for v in gen:
                    y=tuple((a+b)%den for a,b in zip(u,v))
                    if y not in group: group.add(y); queue.append(y)
            assert len(group)==den//7
            group.remove(zero); U=np.array(list(group))
            U+=den*((U==0)&op[i])
            X=U@R[i].T; assert np.all(X%den==0)
            reps.extend((X//den).tolist())
    reps=np.array(sorted(reps,key=lambda x:(sum(x),x)),dtype=np.int32)
    assert len(reps)==sum(a*b for a,b in hist.items())
    # Remove entire batches with an exact dominance comparison rather than one query per boundary.
    left=np.ones(len(reps),dtype=bool)
    hh=reps@F.T
    assert np.min(hh)>0 and np.all(reps@J%7==0)
    binseeds=0
    for u in range(1,1<<k):
        g=np.array([(u>>j)&1 for j in range(k)])
        if g@J%7: continue
        h=F@g
        if min(h)>=0 and lr(*abc(ids,g))==4:
            binseeds+=1
            ii=np.flatnonzero(left)
            left[ii[np.all(hh[ii]>=h,axis=1)]]=False
    bybin=int((~left).sum()); new=0
    while left.any():
        i=int(left.argmax()); g=reps[i]; x=abc(ids,g); n=lr(*x)
        if n<4: raise RuntimeError(("SMALL",t,g.tolist(),x,n))
        new+=1; ii=np.flatnonzero(left)
        left[ii[np.all(hh[ii]>=hh[i],axis=1)]]=False
    return nf,len(V),sum(hist.values()),len(reps),binseeds,bybin,new,int(reps.sum(axis=1).max())-k

def loss(m):
    u=[0]+[j+1 for j in range(6) if m>>j&1]+[7]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(u,u[1:]))
def rev(m): return int(f"{m:06b}"[::-1],2)
P=sorted((sum(m.bit_count() for m in t),15-sum(map(loss,t)),t)
         for t in CR(range(1,64),3) if t<=tuple(sorted(map(rev,t))) and 7<=15-sum(map(loss,t))<=13)
print("target counts by (positive gaps,fiber dimension)",sorted(Counter((k,d) for k,d,t in P).items()),flush=True)
start=time.monotonic(); total=Counter(); out=Counter(); maxex=0
for k,d,t in P:
    if k!=10: continue
    res=check(t)
    if res is None: out["infeasible"]+=1
    else:
        nf,nr,nt,npnt,bs,bb,new,mx=res; out["certified"]+=1
        total.update(dict(simplices=nt,residues=npnt,binary_seeds=bs,binary_translations=bb,
                          new_seeds=new,new_translations=npnt-bb-new))
        maxex=max(maxex,mx)
    i=sum(out.values())
    if i%20==0 or time.monotonic()-start>242:
        print("through",t,dict(out),dict(total),"max excess",maxex,"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>242: break
print("FINAL",t,dict(out),dict(total),"max excess",maxex,"seconds",round(time.monotonic()-start,1))
```
