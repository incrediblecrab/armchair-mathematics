```python
from itertools import combinations_with_replacement, product
from collections import Counter
import numpy as np

# Exhaust all full-span marked unions A . (s*A+v), s=1 or -1.
# If A has affine rank a, its affine dependency code has dimension 8-a
# and contains the all-ones word. For a=5 its other two rows give nine
# points in the ternary plane, up to AGL(2,3) and coordinate permutation.
def rref(X):
    X=np.array(X,dtype=int,ndmin=2)%3
    i=0; piv=[]
    for j in range(X.shape[1]):
        k=next((k for k in range(i,len(X)) if X[k,j]),None)
        if k is None: continue
        X[[k,i]]=X[[i,k]]
        X[i]=X[i]*X[i,j]%3
        t=X[:,j].copy(); t[i]=0
        X=(X-t[:,None]*X[i])%3
        piv.append(j); i+=1
        if i==len(X): break
    return X[:i],piv

def marks(a):
    t=7-a; q=3**t; pw=3**np.arange(t,dtype=int)
    g=(np.arange(q)[:,None]//pw%3).astype(int)
    maps=[]
    for ent in product(range(3),repeat=t*t):
        M=np.array(ent,dtype=int).reshape(t,t)
        if len(rref(M)[1])!=t: continue
        for b in g: maps.append(((g@M+b)%3)@pw)
    seen=set(); result=[]
    for seq in combinations_with_replacement(range(q),9):
        if seq in seen: continue
        w=g[list(seq)].T
        if np.any(w.sum(axis=1)%3): continue
        D=np.vstack((np.ones(9,dtype=int),w))
        R,pi=rref(D)
        if len(pi)!=t+1: continue
        seen.update(tuple(sorted(f[list(seq)])) for f in maps)
        dep=np.array(list(product(range(3),repeat=len(D))))@D%3
        if np.any(((dep==1).sum(axis=1)==3)&((dep==2).sum(axis=1)==0)):
            continue
        free=sorted(set(range(9))-set(pi))
        K=np.zeros((len(free),9),int)
        K[:,free]=np.eye(len(free),dtype=int)
        K[:,pi]=-R[:,free].T%3
        ev=[np.ones(9,dtype=int)]
        for row in K:
            if len(rref(ev+[row])[1])>len(ev): ev.append(row)
        A=np.array(ev[1:]).T
        assert A.shape==(9,a) and not np.any(A.sum(axis=0)%3)
        result.append((seq,A))
    return result

words=np.array(list(product(range(3),repeat=9)),dtype=np.int16)
def run(r,models):
    n=2*r+3; Q=3**r; pw=3**np.arange(r)
    g=(np.arange(Q)[:,None]//pw%3).astype(np.int16)
    neg=((-g%3)@pw).astype(np.int16)
    add=np.stack([((g+v)%3)@pw for v in g]).astype(np.int16)
    def cap_clique(H,y,need,hole,sm,third):
        edges=hole[add[y,sm]] & (sm!=y)
        np.fill_diagonal(edges,False)
        if max(edges.sum(axis=1))<need-1: return False
        adj=[int.from_bytes(b.tobytes(),"little") for b in
             np.packbits(edges,axis=1,bitorder="little")]
        def rec(P,k,prev):
            if k==1: return bool(P)
            if P.bit_count()<k: return False
            left=P; order=[]; colors=[]; c=0
            while left:
                c+=1; q=left
                while q:
                    bit=q&-q; i=bit.bit_length()-1
                    order.append(i); colors.append(c)
                    left^=bit; q&=~(adj[i]|bit)
            for i,c in zip(reversed(order),reversed(colors)):
                if c<k: return False
                z=P&adj[i]
                if z:
                    for j in prev:
                        b=int(third[i,j])
                        if b>=0: z&=~(1<<b)
                    if rec(z,k-1,prev+(i,)): return True
                P&=~(1<<i)
            return False
        return rec((1<<len(H))-1,need,())

    counts=Counter(); hard=[]; clique_jobs=[]
    for a in (r-1,r):
        for tag,(seq,A) in enumerate(models[a]):
            pts=A@pw[:a]
            for sign in (1,-1):
                if a<r:
                    # Any v outside the affine span is equivalent under a
                    # shear, because A was translated into a linear flat.
                    centers=[int(pw[a])]
                else:
                    # Grade 1-s represents the affine transformation law
                    # v -> Lv+(1-s)b. Equal dependency columns may be
                    # permuted. A coset's minimum key is an orbit invariant.
                    W=words[words.sum(axis=1)%3==(1-sign)%3]
                    ids=((W@A)%3)@pw
                    cls=np.array(seq)
                    keys=np.stack([((W[:,cls==i]==1).sum(axis=1)*10+
                                     (W[:,cls==i]==2).sum(axis=1))
                                   for i in sorted(set(seq))],axis=1)
                    vk={}
                    for v,key in zip(ids,keys):
                        key=tuple(key)
                        if v not in vk or key<vk[v]: vk[v]=key
                    assert len(vk)==Q
                    centers=sorted({key:v for v,key in vk.items()}.values())
                for v in centers:
                    B=add[v,pts if sign==1 else neg[pts]]
                    M=np.r_[pts,B]
                    dp=np.zeros((19,Q),np.int64); dp[0,0]=1
                    for x in M: dp[1:]+=dp[:-1][:,add[neg[x]]]
                    assert dp[18,0]==1
                    if dp[3,0]:
                        counts[a,sign,"triple"]+=1; continue
                    holes=[(int(np.count_nonzero(dp[h-3]==0)),h)
                           for h in range(3,n+1)]
                    if min(holes)[0]==0:
                        counts[a,sign,"full deletion layer"]+=1; continue
                    if any(m<min(h+1,(n+1)//2) for m,h in holes if h<n):
                        counts[a,sign,"prefix site bound"]+=1; continue
                    # Save the smallest suitable layer for the exact graph
                    # test, so every marked union is enumerated first.
                    m,h=min((m,h) for m,h in holes if h<=n-2)
                    clique_jobs.append((m,a,tag,sign,int(v),h,dp[h-3]==0))
    print("rank",r,"pre-clique classification",dict(sorted(counts.items())),
          "residuals by hole count",sorted(Counter(j[0] for j in clique_jobs).items()),
          flush=True)
    for m,a,tag,sign,v,h,hole in sorted(clique_jobs,key=lambda j:j[:-1]):
        if m>190:
            counts[a,sign,"not tested above 190 holes"]+=1
            hard.append((a,tag,sign,v,h,m)); continue
        H=np.flatnonzero(hole); need=min(h+1,(n+1)//2)
        sm=add[np.ix_(H,H)]
        pos=np.full(Q,-1,np.int16); pos[H]=np.arange(m)
        third=pos[neg[sm]]
        # Choose an (h+1)-prefix with >=need distinct sites; its sum s
        # makes their reflected translates s-x lie in H. One outside
        # term yields a common y for a cap clique on those sites.
        if any(cap_clique(H,y,need,hole,sm,third) for y in range(Q)):
            counts[a,sign,"single outsider survives"]+=1
            hard.append((a,tag,sign,v,h,m))
        else:
            counts[a,sign,"single outsider excluded"]+=1
    print("rank",r,"full-span representatives",sum(counts.values()),
          "classification (mark rank,sign,test)",dict(sorted(counts.items())),
          "remaining (mark rank,type,sign,center,h,holes)",hard,flush=True)

models={a:marks(a) for a in (5,6,7)}
print("exact affine classes of triple-free zero nines",
      {a:len(v) for a,v in models.items()},flush=True)
for rank in (6,7): run(rank,models)
```
