```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import time
import numpy as np

# Lift the COMMON cuts of the three-active-column bins. For each possible
# free kernel reduction K, test entire cosets above its low-digit vectors.
# This certifies all tables of a bin at once, without specifying the labels.
start = time.monotonic()
@lru_cache(None)
def comp(s,caps):
    if not caps:
        return ((),) if s == 0 else ()
    return tuple((v,)+u for v in range(max(0,s-sum(caps[1:])),min(s,caps[0])+1)
                 for u in comp(s-v,caps[1:]))
def bins(n,hi,lo):
    out={}
    for v in comp(37,(hi,)*n):
        if min(v)>=lo and tuple(sorted(v,reverse=True))==v:
            out.setdefault(tuple(a//6 for a in v),[]).append(v)
    return out

M=np.array([[(m>>i)&1 for i in range(4)] for m in range(1,16)],dtype=np.int16)
J=np.array([[(m>>j)&1 for j in range(3)] for m in range(8)],dtype=np.int16)
ni,nj=M.sum(1),J.sum(1)
def lower(rs,cs):
    r,c=np.array(rs),np.array(cs)
    a=(r@M.T).min(0)[:,None]+(c@J.T).min(0)-37
    b=np.stack([(np.maximum(0,r-6*(3-k))@M.T).min(0) for k in range(4)],1)[:,nj]
    e=np.stack([(np.maximum(0,c-6*(4-k))@J.T).min(0) for k in range(5)])[ni]
    return (2*ni[:,None]*nj+np.maximum(np.maximum(b,e),a)).astype(np.int16)

D=[(np.arange(3**n)[:,None]//(3**np.arange(n)))%3 for n in range(9)]
wr,wc=3**np.arange(3),3**np.arange(5)
radd=((D[3][:,None]+D[3])%3)@wr
cadd=((D[5][:,None]+D[5])%3)@wc
def add(a,b):
    return 27*cadd[a//27,b//27]+radd[a%27,b%27]
neg=(-D[8]%3)@(3**np.arange(8))
carry=(-(D[8]!=0).astype(int)%3)@(3**np.arange(8))

def spaces(n,k):
    out=[]
    for piv in combinations(range(n),k):
        free=[(i,j) for i in range(k) for j in range(piv[i]+1,n) if j not in piv]
        for vals in product(range(3),repeat=len(free)):
            b=np.zeros((k,n),dtype=int)
            for i,j in enumerate(piv): b[i,j]=1
            for (i,j),v in zip(free,vals): b[i,j]=v
            out.append((D[k]@b%3)@(3**np.arange(n)))
    return np.array(out)
Ps=[spaces(5,k) for k in range(4)]
Ws=[]
for d in range(4):
    gr=[]
    for w in spaces(3,3-d):
        co=radd[:,w]
        reps=np.unique(co.min(1))
        gr.append((w,reps,(1<<co).sum(1)))
    Ws.append(gr)
def kernels(h):
    if h[0]: return
    bits=(h|h[neg]).reshape(243,27)@(1<<np.arange(27))
    for d,gr in enumerate(Ws):
        for w,reps,masks in gr:
            if bits[0]&masks[0]: continue
            full=((bits[:,None]&masks[reps])!=0).all(1)
            for p in Ps[d][~full[Ps[d]].any(1)]:
                opts=[reps[(bits[p[3**i]]&masks[reps])==0] for i in range(d)]
                for v in product(*opts):
                    s=(D[d]@D[3][np.array(v,dtype=int)]%3)@wr
                    if not (bits[p]&masks[s]).any():
                        yield (27*p[:,None]+radd[s[:,None],w]).ravel()

@lru_cache(maxsize=2048)
def rdata(top,t):
    v=tuple(map(int,D[3][t]))
    v=v+((-sum(v))%3,)
    f=np.array(comp((45-sum(v))//3,tuple((a-b)//3 for a,b in zip(top,v))),dtype=np.int16).reshape(-1,4)
    return (3*f+v)@M.T,(f[:,:3]%3)@wr
@lru_cache(maxsize=2048)
def cdata(top,t):
    v=tuple(map(int,D[5][t]))
    v=v+((-sum(v))%3,)
    f=np.array(comp((45-sum(v))//3,tuple((a-b)//3 for a,b in zip(top,v))),dtype=np.int16).reshape(-1,6)
    c=(3*f+v).astype(np.int16)
    return c[:,:3]@(1-J).T,np.stack([np.minimum(c[:,3:],2*k).sum(1) for k in range(5)]).astype(np.int16),(f[:,:5]%3)@wc

def common(lb,rt,ct,t):
    rr,rid=rdata(rt,t%27)
    complement,thin,cid=cdata(ct,t//27)
    ok=np.ones((len(cid),len(rid)),dtype=bool)
    # First minimize over the three thin-column cuts independently.
    # Among the remaining 8 cuts, retain the tightest for each row subset.
    for i,k in enumerate(ni):
        lim=(complement+lb[i]).min(1)+thin[k]
        ok &= lim[:,None]>=rr[:,i]
    h=np.zeros(6561,dtype=bool)
    h[(27*cid[:,None]+rid)[ok]]=True
    return h

def coset_misses(h,K):
    a=np.flatnonzero(~h)
    if len(a)<27: return False
    for k in K[1:]:
        a=a[~h[add(a,k)]]
        if not len(a): return False
    return True

def test(rs,cs,deadline):
    lb=lower(rs,cs)
    rt=tuple(map(int,12+np.min(rs,0)))
    ct=tuple(map(int,8+np.min(cs,0)))+(8,8,8)
    base=common(lb,rt,ct,0)
    if base[0]: return "nine",0,0
    cache={}
    n=0
    for K in kernels(base):
        if time.monotonic()>deadline: return "budget",n,len(cache)
        n+=1
        assert K[0]==0 and len(set(K))==27
        ts=sorted((int(t) for t in K if 0<t<neg[t]),
                  key=lambda t:(t not in cache,-np.count_nonzero(D[8][t]),t))
        for t in ts:
            if t not in cache:
                h=common(lb,rt,ct,t)
                h |= common(lb,rt,ct,int(neg[t]))[add(carry[t],neg)]
                cache[t]=h
            if not coset_misses(cache[t],K): break
        else:
            return "common cuts insufficient",n,len(cache)
    return ("lift" if n else "ternary"),n,len(cache)

def exists(r,c):
    return all(sum(r[:k])<=sum(min(6*k,v) for v in c) for k in (1,2,3))
rb,cb=bins(4,18,0),bins(3,24,1)
cases=[]
for i,rs in rb.items():
    for j,cs in cb.items():
        valid=sum(exists(r,c) for r in rs for c in cs)
        if valid: cases.append((valid,i,j))
assert sum(z[0] for z in cases)==10279
stats,profiles=Counter(),Counter()
examined=layers=0
for v,i,j in sorted(cases,reverse=True):
    now=time.monotonic()
    if now-start>250: break
    key,n,l=test(rb[i],cb[j],min(now+4.0,start+255))
    if not stats[key]:
        print("first",key,"row/column surplus bins",i,j,"profiles",v,
              "ternary kernels examined",n,"nonzero layer pairs",l,flush=True)
    stats[key]+=1
    profiles[key]+=v
    examined+=n
    layers+=l
print("processed",sum(stats.values()),"of",len(cases),"nonempty bins",dict(stats),
      "feasible sorted profiles",dict(profiles),"of 10279",
      "certified for every additive labelling",sum(profiles[k] for k in ("nine","ternary","lift")),
      "kernels examined",examined,"paired nonzero layers",layers)
```
