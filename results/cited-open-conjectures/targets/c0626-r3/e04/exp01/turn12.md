```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import time
import numpy as np

# Cover the three-active-column stratum adaptively. A node is a set of
# feasible sorted total profiles. Use the exact minimum of each cut over
# the whole node; split only if those common margins leave a possible kernel.
start = time.monotonic()
@lru_cache(None)
def comp(s,c):
    if not c:
        return ((),) if s == 0 else ()
    return tuple((i,)+u for i in range(max(0,s-sum(c[1:])),min(s,c[0])+1)
                 for u in comp(s-i,c[1:]))
def parts(n,h,l):
    return [v for v in comp(37,(h,)*n) if min(v)>=l and all(a>=b for a,b in zip(v,v[1:]))]

M=np.array([[(m>>i)&1 for i in range(4)] for m in range(16)],dtype=np.int16)
J=np.array([[(m>>j)&1 for j in range(3)] for m in range(8)],dtype=np.int16)
ni,nj=M.sum(1),J.sum(1)
def bounds(r,c):
    s=M@r
    lo=M@np.maximum(0,r-12)
    hi=M@np.minimum(6,r)
    L=np.maximum(lo[:,None],c-hi[::-1,None])
    U=np.minimum(hi[:,None],c-lo[::-1,None])
    return (2*ni[:,None]*nj+np.maximum(L@J.T,s[:,None]-U@(1-J).T))[1:]
profiles=[]
lbs=[]
for r in parts(4,18,0):
    for c in parts(3,24,1):
        if all(sum(r[:k])<=sum(min(6*k,v) for v in c) for k in (1,2,3)):
            profiles.append(r+c)
            lbs.append(bounds(np.array(r),np.array(c)))
A=np.array(profiles)
B=np.array(lbs,dtype=np.int16)
assert len(A)==10279

D=[(np.arange(3**n)[:,None]//(3**np.arange(n)))%3 for n in range(9)]
wr,wc=3**np.arange(3),3**np.arange(5)
ra=((D[3][:,None]+D[3])%3)@wr
ca=((D[5][:,None]+D[5])%3)@wc
def add(u,v):
    return 27*ca[u//27,v//27]+ra[u%27,v%27]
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
        co=ra[:,w]
        reps=np.unique(co.min(1))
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
                    s=(D[d]@D[3][np.array(v,dtype=int)]%3)@wr
                    if not (bits[p]&masks[s]).any():
                        yield (27*p[:,None]+ra[s[:,None],w]).ravel()

@lru_cache(maxsize=1024)
def rdata(top,t):
    v=tuple(map(int,D[3][t]))
    v=v+((-sum(v))%3,)
    f=np.array(comp((45-sum(v))//3,tuple((a-b)//3 for a,b in zip(top,v))),dtype=np.int16).reshape(-1,4)
    return (3*f+v)@M[1:].T,(f[:,:3]%3)@wr
@lru_cache(maxsize=1024)
def cdata(top,t):
    v=tuple(map(int,D[5][t]))
    v=v+((-sum(v))%3,)
    f=np.array(comp((45-sum(v))//3,tuple((a-b)//3 for a,b in zip(top,v))),dtype=np.int16).reshape(-1,6)
    c=(3*f+v).astype(np.int16)
    return c[:,:3]@(1-J).T,np.stack([np.minimum(c[:,3:],2*k).sum(1) for k in range(5)]).astype(np.int16),(f[:,:5]%3)@wc

def common(lb,rt,ct,t):
    rr,rid=rdata(rt,t%27)
    cp,thin,cid=cdata(ct,t//27)
    ok=np.ones((len(cid),len(rid)),dtype=bool)
    for i,k in enumerate(ni[1:]):
        lim=(cp+lb[i]).min(1)+thin[k]
        ok &= lim[:,None]>=rr[:,i]
    h=np.zeros(6561,dtype=bool)
    h[(27*cid[:,None]+rid)[ok]]=True
    return h

def nine(lb,rt,ct):
    rr=9*np.array(comp(5,tuple(v//9 for v in rt)),dtype=int).reshape(-1,4)@M[1:].T
    cc=9*np.array(comp(5,tuple(v//9 for v in ct[:3])),dtype=int).reshape(-1,3)@(1-J).T
    lim=(cc[:,None,:]+lb).min(2)
    return (lim[:,None,:]>=rr).all(2).any()

def test(ids):
    lb=B[ids].min(0)
    mn=A[ids].min(0)
    rt=tuple(map(int,mn[:4]+12))
    ct=tuple(map(int,mn[4:]+8))+(8,8,8)
    if nine(lb,rt,ct): return "divisible"
    h=common(lb,rt,ct,0)
    assert not h[0]
    cache={}
    n=0
    for K in kernels(h):
        n+=1
        if n>45 and len(ids)>1: return "split"
        for t in sorted((int(t) for t in K if 0<t<neg[t]),
                        key=lambda t:(t not in cache,-np.count_nonzero(D[8][t]),t)):
            if t not in cache:
                ht=common(lb,rt,ct,t)
                ht |= common(lb,rt,ct,int(neg[t]))[add(carry[t],neg)]
                cache[t]=ht
            ht=cache[t]
            a=np.flatnonzero(~ht)
            for k in K[1:]:
                if not len(a): break
                a=a[~ht[add(a,k)]]
            if not len(a): break
        else: return "split"
    return "lift" if n else "ternary"

# Start from the 114 reproducible width-six bins. Prioritize large nodes
# in breadth-first order, so a timeout has an exact coverage accounting.
import heapq
queue=[]
serial=0
def push(ids):
    global serial
    serial+=1
    heapq.heappush(queue,(-len(ids),serial,ids))
bins={}
for i,v in enumerate(A):
    bins.setdefault(tuple(v//6),[]).append(i)
for v in bins.values(): push(np.array(v))
cert,nodes=Counter(),Counter()
stuck=[]
while queue and time.monotonic()-start<246:
    _,_,ids=heapq.heappop(queue)
    z=test(ids)
    nodes[z]+=1
    if z!="split":
        cert[z]+=len(ids)
        continue
    if len(ids)==1:
        stuck.append(ids[0])
        continue
    a=A[ids]
    # Choose the widest coordinate with two substantial child groups.
    candidates=[]
    for j in range(7):
        for s in np.unique(a[:,j])[:-1]:
            left=a[:,j]<=s
            k=int(left.sum())
            candidates.append(((int(np.ptp(a[:,j]))+1)*min(k,len(ids)-k),j,s))
    _,j,s=max(candidates)
    f=a[:,j]<=s
    push(ids[f]);push(ids[~f])
pending=-sum(t[0] for t in queue)
assert sum(cert.values())+len(stuck)+pending==10279
print("exact sorted profiles covered for every additive C9^5 labelling:",dict(cert),
      "total",sum(cert.values()),"of 10279; singleton common-cut failures",len(stuck),
      "pending",pending,"nodes examined",dict(nodes))
if stuck: print("first unresolved total profile, row then column surplus:",A[stuck[0]].tolist())
```
