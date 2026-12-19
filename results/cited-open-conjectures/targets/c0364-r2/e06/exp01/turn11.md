```python
import os
for v in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[v]="1"
engine=r'''
from itertools import combinations as C, combinations_with_replacement as CR, permutations, islice
from collections import Counter, deque
from functools import lru_cache
import time, numpy as np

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
def abc(g):
    a,b,c=[tuple(sum(g[i+j:i+6]) for j in range(7)) for i in (0,6,12)]
    q,r=divmod(sum(a+b+c),7)
    return None if r else (a,b,tuple(q-x for x in c[::-1]))
def bits(t): return tuple((m>>j)&1 for m in t for j in range(6))
def rev(m): return int(f"{m:06b}"[::-1],2)
def loss(m):
    u=[0]+[j+1 for j in range(6) if m>>j&1]+[7]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(u,u[1:]))
S=set(); P=[]
for t in CR(range(1,64),3):
    if t>tuple(sorted(map(rev,t))): continue
    d=15-sum(map(loss,t)); k=sum(map(int.bit_count,t))
    if 7<=d<=13: P.append((d,k,t))
    x=abc(bits(t))
    if x is not None and lr(*x)==4:
        S.update(permutations(t)); S.update(permutations(map(rev,t)))
S=np.array(sorted(S)); G=((S[:,:,None]>>np.arange(6))&1).reshape(-1,18)
H=[]
for r in range(1,7):
    sub=list(C(range(7),r))
    sh={u:tuple((v-i) for i,v in reversed(list(enumerate(u)))) for u in sub}
    val={u:tuple(7*sum(v<j for v in u)-r*j for j in range(1,7)) for u in sub}
    H.append(np.array([val[i]+val[j]+val[tuple(6-v for v in h[::-1])] for i in sub for j in sub for h in sub
                       if sum(sh[h])==sum(sh[i])+sum(sh[j]) and lr(sh[i],sh[j],sh[h],2)==1]))
def setup(ids):
    k=len(ids); forms=[]
    for hh in H:
        A=hh[:,ids]
        if np.any(~A.any(axis=1)): return None
        A=np.unique(A[np.any(A<0,axis=1)],axis=0)
        A=A[np.argsort(A.sum(axis=1),kind="stable")]
        keep=np.empty_like(A); m=0
        for row in A:
            if m and np.any(np.all(keep[:m]<=row,axis=1)): continue
            keep[m]=row; m+=1
        forms.extend(keep[:m])
    F=np.array(forms); F=np.unique(F//np.gcd.reduce(abs(F),axis=1)[:,None],axis=0)
    return np.vstack((np.eye(k,dtype=int),F[np.argsort(F.sum(axis=1),kind="stable")]))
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
def triang(V,Z):
    @lru_cache(None)
    def children(R): return maximal((z&R) for z in Z if not z&(R&-R))
    def pull(R,d,prefix):
        if R.bit_count()==d:
            yield prefix+tuple(indices(R)); return
        a=R&-R
        faces=children(R); assert faces
        for f in faces:
            assert f.bit_count()>=d-1
            yield from pull(f,d-1,prefix+(a.bit_length()-1,))
    return pull((1<<len(V))-1,V.shape[1],())
def check(t):
    ids=np.flatnonzero(bits(t)); k=len(ids); J=ids%6+1
    F=setup(ids)
    if F is None: return None
    V=rays(F)
    if not len(V) or np.any(F@V.sum(axis=0)==0): return None
    assert np.min(F@V.T)>=0
    V*=np.where((V@J)%7==0,1,7)[:,None]
    V=V[np.lexsort((-np.count_nonzero(F@V.T==0,axis=0),V.sum(axis=1)))]
    masks=[sum(1<<int(i) for i in np.flatnonzero(row==0)) for row in F@V.T]
    Z=maximal(masks); F=np.ascontiguousarray(F[[masks.index(mask) for mask in Z]],dtype=np.int32)
    it=triang(V,Z)
    B=np.eye(k,dtype=np.int64); B[0,:]=(-pow(int(J[0]),-1,7)*J)%7; B[0,0]=7
    target=V.sum(axis=0); E=np.eye(k,dtype=np.int64); reps=[]; nt=0
    while batch:=list(islice(it,512)):
        nt+=len(batch); R=V[np.array(batch)].transpose(0,2,1)
        q=np.abs(np.rint(np.linalg.det(R)).astype(np.int64))
        assert np.all((q>0)&(q<10**7)&(q%7==0))
        T=np.rint(q[:,None,None]*np.linalg.inv(R)).astype(np.int64)
        assert np.max(np.abs(T))<10**7 and np.all(T@R==q[:,None,None]*E)
        signs=T@target
        lead=np.take_along_axis(T,np.argmax(T!=0,axis=2)[:,:,None],axis=2)[:,:,0]
        op=(signs>0)|((signs==0)&(lead>0))
        reps.append((R@op[:,:,None])[:,:,0])
        TB=(T@B)%q[:,None,None]
        assert not np.any(TB[q==7])
        for i in np.flatnonzero(q!=7):
            den=int(q[i]); gen={tuple(r) for r in TB[i].T if np.any(r)}
            zero=(0,)*k; group={zero}; queue=deque([zero])
            while queue:
                u=queue.popleft()
                for v in gen:
                    y=tuple((a+b)%den for a,b in zip(u,v))
                    if y not in group: group.add(y); queue.append(y)
            assert len(group)==den//7
            group.remove(zero); U=np.array(list(group))
            U+=den*((U==0)&op[i]); X=U@R[i].T; assert np.all(X%den==0)
            reps.append(X//den)
    W=np.concatenate(reps)
    assert np.min(W)>0 and np.max(W)<1000 and np.all(W@J%7==0)
    W=W[np.lexsort(tuple(W[:,j] for j in reversed(range(k)))+(W.sum(axis=1),))].astype(np.int32)
    seeds=G[np.all((S&np.array(t))==S,axis=1)][:,ids]
    Bslack=(seeds@F.T).astype(np.int16)
    assert np.min(Bslack,initial=0)>=0
    direct=[]; directh=[]; bb=0
    for start in range(0,len(W),2048):
        W0=W[start:start+2048]
        h=W0@F.T
        assert np.min(h)>0 and np.max(h)<32767
        h=h.astype(np.int16); left=np.arange(len(h))
        def remove(left,y):
            return left[~np.all(h[left]>=y,axis=1)]
        for y in Bslack:
            left=remove(left,y)
            if not len(left): break
        bb+=len(h)-len(left)
        for y in directh:
            if not len(left): break
            left=remove(left,y)
        while len(left):
            i=left[0]; g=W0[i]; full=np.zeros(18,dtype=int); full[ids]=g
            x=abc(tuple(full.tolist())); n=lr(*x)
            if n<4: raise RuntimeError(("SMALL",t,g.tolist(),x,n))
            direct.append(tuple(g)); directh.append(h[i].copy()); left=remove(left,h[i])
    return dict(certified=1,simplices=nt,residues=len(W),binary_translations=bb,
                direct_seeds=len(direct),new_translations=len(W)-bb-len(direct)),int(W.sum(axis=1).max())-k
'''
import zlib,base64
print("REUSABLE_ENGINE",base64.b85encode(zlib.compress(engine.encode(),9)).decode(),flush=True)
exec(engine)
sel=sorted((d,k,t) for d,k,t in P if (d==7 and k>=12) or (d==8 and k==12))
start=time.monotonic(); total={}; mx={}
for i,(d,k,t) in enumerate(sel,1):
    key=(d,k); total.setdefault(key,Counter()); mx.setdefault(key,0)
    res=check(t)
    if res is None: total[key]["infeasible"]+=1
    else:
        cnt,x=res; total[key].update(cnt); mx[key]=max(x,mx[key])
    if i%50==0 or i in (357,437) or time.monotonic()-start>263:
        print("index",i,key,t,dict(total[key]),"maxex",mx[key],"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>263: break
print("FINAL",i,key,t,total,mx,flush=True)
```
