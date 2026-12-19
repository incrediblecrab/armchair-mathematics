```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import time
import numpy as np

# Three active columns, min cell 2. Strengthen the previous lift sieve:
# the 13 projective directions of a ternary kernel cannot independently
# choose their missing cosets. All choices must come from ONE linear map.
start = time.monotonic()
@lru_cache(None)
def comp(s,c):
    if not c: return ((),) if s == 0 else ()
    return tuple((v,)+w for v in range(max(0,s-sum(c[1:])),min(s,c[0])+1)
                 for w in comp(s-v,c[1:]))
def parts(n,h,l):
    return [v for v in comp(37,(h,)*n) if min(v)>=l and all(a>=b for a,b in zip(v,v[1:]))]

M=np.array([[(m>>i)&1 for i in range(4)] for m in range(16)],dtype=np.int16)
J=np.array([[(m>>i)&1 for i in range(3)] for m in range(8)],dtype=np.int16)
ni,nj=M.sum(1),J.sum(1)
profiles=[]; cuts=[]
for r0 in parts(4,18,0):
    r=np.array(r0)
    s=M@r; lo=M@np.maximum(0,r-12); hi=M@np.minimum(6,r)
    for c0 in parts(3,24,1):
        if not all(sum(r0[:k])<=sum(min(6*k,v) for v in c0) for k in (1,2,3)): continue
        c=np.array(c0)
        l=np.maximum(lo[:,None],c-hi[::-1,None])
        u=np.minimum(hi[:,None],c-lo[::-1,None])
        cuts.append((2*ni[:,None]*nj+np.maximum(l@J.T,s[:,None]-u@(1-J).T))[1:])
        profiles.append(r0+c0)
A=np.array(profiles); B=np.array(cuts,dtype=np.int16)
assert len(A)==10279

pw=[3**np.arange(n) for n in range(9)]
D=[np.arange(3**n)[:,None]//pw[n]%3 for n in range(9)]
ra=((D[3][:,None]+D[3])%3)@pw[3]
ca=((D[5][:,None]+D[5])%3)@pw[5]
neg=(-D[8]%3)@pw[8]
carry=(-(D[8]!=0).astype(int)%3)@pw[8]
def add(x,y): return 27*ca[x//27,y//27]+ra[x%27,y%27]
def spaces(n,k):
    out=[]
    for piv in combinations(range(n),k):
        free=[(i,j) for i in range(k) for j in range(piv[i]+1,n) if j not in piv]
        for vals in product(range(3),repeat=len(free)):
            b=np.zeros((k,n),dtype=int)
            for i,j in enumerate(piv): b[i,j]=1
            for (i,j),v in zip(free,vals): b[i,j]=v
            out.append((D[k]@b%3)@pw[n])
    return np.array(out)
Ps=[spaces(5,k) for k in range(4)]; Ws=[]
for d in range(4):
    gr=[]
    for w in spaces(3,3-d):
        co=ra[:,w]; reps=np.unique(co.min(1))
        gr.append((w,reps,(1<<co).sum(1)))
    Ws.append(gr)
def kernels(h):
    bits=(h|h[neg]).reshape(243,27)@(1<<np.arange(27))
    for d,gr in enumerate(Ws):
        for w,reps,masks in gr:
            if bits[0]&masks[0]: continue
            full=((bits[:,None]&masks[reps])!=0).all(1)
            for p in Ps[d][~full[Ps[d]].any(1)]:
                opts=[reps[(bits[p[3**i]]&masks[reps])==0] for i in range(d)]
                for v in product(*opts):
                    s=(D[d]@D[3][np.array(v,dtype=int)]%3)@pw[3]
                    if not (bits[p]&masks[s]).any():
                        yield (27*p[:,None]+ra[s[:,None],w]).ravel()

@lru_cache(maxsize=1024)
def rdata(top,t):
    v=tuple(map(int,D[3][t])); v+=((-sum(v))%3,)
    f=np.array(comp((45-sum(v))//3,tuple((a-b)//3 for a,b in zip(top,v))),dtype=np.int16).reshape(-1,4)
    return (3*f+v)@M[1:].T,(f[:,:3]%3)@pw[3]
@lru_cache(maxsize=1024)
def cdata(top,t):
    v=tuple(map(int,D[5][t])); v+=((-sum(v))%3,)
    f=np.array(comp((45-sum(v))//3,tuple((a-b)//3 for a,b in zip(top,v))),dtype=np.int16).reshape(-1,6)
    c=(3*f+v).astype(np.int16)
    return c[:,:3]@(1-J).T,np.stack([np.minimum(c[:,3:],2*k).sum(1) for k in range(5)]),(f[:,:5]%3)@pw[5]

def common(lb,rt,ct,t):
    rr,rid=rdata(rt,t%27); cp,thin,cid=cdata(ct,t//27)
    ok=np.ones((len(cid),len(rid)),dtype=bool)
    for i,k in enumerate(ni[1:]):
        ok &= ((cp+lb[i]).min(1)+thin[k])[:,None]>=rr[:,i]
    h=np.zeros(6561,dtype=bool)
    h[(27*cid[:,None]+rid)[ok]]=True
    return h

def rref(a):
    a=a.copy()%3; k=0; piv=[]
    for j in range(a.shape[1]):
        z=np.flatnonzero(a[k:,j])
        if not len(z): continue
        i=k+z[0]; a[[k,i]]=a[[i,k]]
        a[k]=a[k]*a[k,j]%3
        v=a[:,j].copy(); v[k]=0
        a=(a-v[:,None]*a[k])%3
        piv.append(j); k+=1
        if k==len(a): break
    return a[:k],piv

scalar=np.stack([(n*D[5]%3)@pw[5] for n in range(3)])
lines=[v for v in D[3][1:] if v[np.flatnonzero(v)[0]]==1]
def consistent(ds,ok):
    # ok[l,q] means a putative correction map Z may have ds[l] Z=q.
    # Choose a basis of directions with the smallest allowed domains.
    order=np.argsort(ok.sum(1),kind="stable")
    ids=[]
    for j in order:
        if len(rref(ds[ids+[j]])[1])>len(ids): ids.append(int(j))
        if len(ids)==3: break
    E=ds[ids]
    lookup=np.argsort(((D[3]@E)%3)@pw[3])
    coeff=D[3][lookup[ds@pw[3]]]
    assert np.array_equal(coeff@E%3,ds)
    ru,rv,rw=[np.flatnonzero(ok[j]) for j in ids]
    for u in ru:
        poss=np.ones((len(rv),len(rw)),dtype=bool)
        for j in order:
            if j in ids: continue
            a,b,c=coeff[j]
            uv=ca[scalar[a,u],scalar[b,rv]]
            poss &= ok[j,ca[uv[:,None],scalar[c,rw]]]
            if not poss.any(): break
        if poss.any():
            i,k=np.argwhere(poss)[0]
            vals=np.array([u,rv[i],rw[k]])
            assert ok[np.arange(len(ds)),(coeff@D[5][vals]%3)@pw[5]].all()
            return True
    return False

stats=Counter()
def test(ids,deadline):
    lb=B[ids].min(0); mn=A[ids].min(0)
    rt=tuple(map(int,mn[:4]+12)); ct=tuple(map(int,mn[4:]+8))+(8,8,8)
    base=common(lb,rt,ct,0)
    if base[0]: return "divisible"
    cache={}
    n=joint=0
    for K in kernels(base):
        if time.monotonic()>deadline: return "budget"
        n+=1; stats["ternary kernels examined"]+=1
        U,piv=rref(D[8][K])
        free=[j for j in range(8) if j not in piv]
        assert len(piv)==3
        qmap=((D[8]-D[8][:,piv]@U)[:,free]%3)@pw[5]
        assert (qmap[K]==0).all()
        def priority(v):
            t=int((v@U%3)@pw[8])
            return (min(t,int(neg[t])) not in cache,-np.count_nonzero(D[8][t]),t)
        ds=[]; allowed=[]
        for v in sorted(lines,key=priority):
            raw=v@U; t=int((raw%3)@pw[8]); tn=int(neg[t]); key=min(t,tn)
            if key not in cache:
                h=common(lb,rt,ct,key)
                h |= common(lb,rt,ct,int(neg[key]))[add(carry[key],neg)]
                cache[key]=h
            h=cache[key] if key==t else cache[key][add(carry[t],neg)]
            represented=np.zeros(243,dtype=bool); represented[qmap[h]]=True
            off=qmap[int((raw//3%3)@pw[8])]
            o=~represented[ca[off]]
            if not o.any(): break
            ds.append(v); allowed.append(o)
        else:
            joint+=1; stats["coherence tests"]+=1
            if consistent(np.array(ds),np.array(allowed)):
                return "common margins admit avoiding lift"
            stats["kernels excluded only by coherence"]+=1
    return "coherent lift" if joint else ("single layer" if n else "ternary")

bins={}
for i,v in enumerate(A): bins.setdefault(tuple(v//6),[]).append(i)
counts=Counter(); covered=Counter()
for key,ids in sorted(bins.items(),key=lambda kv:-len(kv[1])):
    now=time.monotonic()
    if now-start>247: break
    z=test(ids,min(start+254,now+5))
    if not counts[z]: print("first",z,"bin",key,"profiles",len(ids),flush=True)
    counts[z]+=1; covered[z]+=len(ids)
print("processed bins",sum(counts.values()),"of",len(bins),dict(counts),
      "sorted feasible profiles",dict(covered),"kernel accounting",dict(stats))
```
