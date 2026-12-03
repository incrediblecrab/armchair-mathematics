```python
from functools import cache, lru_cache
from fractions import Fraction
from math import comb
from pathlib import Path
from heapq import heappush, heappop
import gzip, json, tempfile, time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# For each u, branch on the FIRST middle rank at which a>=u occurs.
# Its leftmost trace forces a prefix and a suffix inequality on every
# slice. Do the same for b>=u after reverse complementation. This also
# branches when the highest remaining diagonal is entirely unoccupied.
start=time.monotonic()
out=Path(tempfile.mkdtemp(prefix="first-occupied-slices17-"))
D=17
B=1260872
DEN=65536

@cache
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

@cache
def L(n,k):
    return sum(C(n,j) for j in range(k+1))

@cache
def K(n,t):
    if t==0: return 1<<n
    r,e=divmod(n-t,2)
    return (1<<e)*L(t+2*r,r)

@cache
def product(d,p,q):
    if not min(p,q): return K(d+p+q,max(p,q))
    s=d//2
    return 2*max(L(p+2*r,r)*L(q+2*s-2*r,s-r) for r in range(s+1))

def U(d,p,q):
    return upper(d,min(p,q),max(p,q))

@cache
def upper(d,p,q):
    n=d+p+q
    if not p: return K(n,q)
    if p==1: return K(n-1,q)
    s=d//2
    base=product(d,p,q)
    single=base
    for r in range(max(0,s-q),min(p,s)+1):
        for x,y,i,t in ((p+2*r,q+2*(s-r)+1,r,s-r),
                        (q+2*(s-r),p+2*r+1,s-r,r)):
            single=max(single,L(x,i)*L(y,t)+sum(
                max(C(x-1,j-1)*C(y,t+1),C(x,j)*C(y-1,t)) for j in range(i+1)))
    box=sum(C(p,a)*C(q,b)*U(d-2*(a+b),2*a,2*b)
            for a in range(min(s,p)+1) for b in range(min(q,s-a-1)+1))
    h=min(max(single,box),K(n,p+q),(K(n,p)*K(n,q))>>n)
    if d>=3 and h>base:
        h=min(h,U(d,p-1,q)+U(d-2,p+1,q),U(d,p,q-1)+U(d-2,p,q+1))
    assert h>=base
    return h

@cache
def uniform(n,p,q,k):
    if not p<=k<=n-q: return 0
    t=max(p,2*k-n+q)
    if t<=max(0,2*k-n): return C(n,k)
    return max(sum(C(t+2*r,i)*C(n-t-2*r,k-i)
                   for i in range(t+r,min(k,t+2*r)+1))
               for r in range(min(k-t,(n-t)//2)+1))

def bits(arr):
    return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")

z=np.arange(1<<D,dtype=np.int32)
pre=np.zeros((18,len(z)),dtype=np.int16)
for j in range(1,18): pre[j]=pre[j-1]+((z>>(j-1))&1)
rank=pre[-1]
peak=np.max(2*pre-np.arange(18)[:,None],axis=0)
cells=[]; ids=[]; full=[]; cap=[]; w=[]; p4=[]
layers=[(a,b) for a in range(5) for b in range(5) if a+b<8]
for a,b in layers:
    good=(peak>=2*a)&(peak>=2*rank+2*b-17)
    prod4=(pre[8]>=4+a)&(rank-pre[9]<=4-b)
    for k in range(18):
        arr=np.flatnonzero(good&(rank==k))
        h=min(len(arr),uniform(17,2*a,2*b,k))
        if not h: continue
        cells.append((a,b,k));ids.append(arr);full.append((1<<len(arr))-1)
        w.append(C(4,a)*C(4,b));cap.append(h);p4.append(bits(prod4[arr]))
assert sum(v*x.bit_count() for v,x in zip(w,p4))==B-2

# Every member must pass the canonical seed at the first occupied rank.
# The additional rank cutoff enforces the NEGATIVE part of the branch.
order=[(side,u) for u in (4,3,2,1) for side in (0,1)]
filters={}
for side,u in order:
    for h in list(range(2*u,18))+[18]:
        f=[]
        for (a,b,k),arr,allbits in zip(cells,ids,full):
            x,y,k0=(a,b,k) if not side else (b,a,17-k)
            if x>=u and k0<h:
                f.append(0); continue
            if h==18:
                f.append(allbits); continue
            inner=pre[h,arr] if not side else h-k+pre[17-h,arr]
            f.append(bits((inner>=x+u)&(17-h-k0+inner>=y)))
        filters[side,u,h]=tuple(f)

rows=[];rhs=[];tags=[]
def add(tag,g,h):
    if sum(max(0,v)*cap[i] for i,v in g)<=h: return
    assert sum(v*p4[i].bit_count() for i,v in g)<=h
    rows.append(g);rhs.append(h);tags.append(tag)
for i in range(5):
    for j in range(5):
        for u in range(i+1):
            for v in range(j+1):
                m,p,q=25-i-j,4-i+2*u,4-j+2*v
                groups={}
                for col,(a,b,k) in enumerate(cells):
                    co=C(4-i,a-u)*C(4-j,b-v)
                    if co: groups.setdefault(4-a+k+b-i+u-v,[]).append((col,co))
                if not groups: continue
                tag=(i,j,u,v)
                if i+j:
                    add(("total",tag),sum(groups.values(),[]),U(m-p-q,p,q))
                for k,g in groups.items():
                    add(("rank",tag,k),g,uniform(m,p,q,k))
index={v:i for i,v in enumerate(cells)}
for l,(a,b,k) in enumerate(cells):
    for t in ((a-1,b,k),(a,b-1,k)):
        if t in index: add(("closure",l,index[t]),[(l,1),(index[t],-1)],0)
rr=[];cc=[];dd=[]
for j,row in enumerate(rows):
    for i,c in row: rr.append(j);cc.append(i);dd.append(c)
A=coo_matrix((dd,(rr,cc)),shape=(len(rows),len(cells))).tocsr()
scale=np.maximum(1,rhs)
Af=A.multiply((1/scale)[:,None]).tocsr()
hh=np.asarray(rhs)/scale
weights=np.asarray(w,dtype=np.int64)
zero=np.zeros(len(w),dtype=np.int64)
duals=[];known=set();costs=None;deficits=None
def learn(caps):
    global costs,deficits
    res=linprog(-weights.astype(float),A_ub=Af,b_ub=hh,
                bounds=list(zip([0]*len(w),caps)),method="highs-ds")
    assert res.success,res.message
    ds=tuple((j,round(float(z)*DEN/int(scale[j])))
             for j,z in enumerate(-res.ineqlin.marginals)
             if z>0 and round(float(z)*DEN/int(scale[j]))>0)
    if ds in known: return
    known.add(ds)
    cov=[0]*len(w);cost=0
    for j,n in ds:
        cost+=n*rhs[j]
        for l,v in rows[j]: cov[l]+=n*v
    rem=[max(0,DEN*wi-z) for wi,z in zip(w,cov)]
    assert cost+sum(c*h for c,h in zip(rem,cap))<2**62
    duals.append((ds,cost,rem))
    costs=np.array([v[1] for v in duals],dtype=np.int64)
    deficits=np.array([v[2] for v in duals],dtype=np.int64)

@lru_cache(maxsize=256)
def masks(key):
    if not key: return tuple(full)
    side,u=order[len(key)-1]
    return tuple(x&y for x,y in zip(masks(key[:-1]),filters[side,u,key[-1]]))

def counts(v):
    return np.fromiter((min(c,x.bit_count()) for x,c in zip(v,cap)),np.int64,len(w))

@cache
def seed(side,u,h):
    if side: return (0,(1<<(17-h))-1,u)
    return (u,(1<<h)-1,0)

@cache
def position(t):
    a,S,b=t
    l=index.get((a,b,S.bit_count()))
    if l is None: return -1,-1
    j=int(np.searchsorted(ids[l],S))
    if j==len(ids[l]) or ids[l][j]!=S: return -1,-1
    return l,j

def valid(key,v):
    for (side,u),h in zip(order,key):
        if h==18: continue
        ix,j=position(seed(side,u,h))
        if ix<0 or not ((v[ix]>>j)&1): return False
    return True

def bound(key,learn_new=False):
    v=masks(key)
    if not valid(key,v): return 0
    if all(not (x&~y) for x,y in zip(v,p4)): return B-2
    caps=counts(v)
    if learn_new: learn(caps)
    return min(int(weights@caps),int(np.min(costs+deficits@caps))//DEN)

def children(key):
    side,u=order[len(key)]
    v=masks(key)
    ranks={k if not side else 17-k
           for (a,b,k),x in zip(cells,v) if x and (b if side else a)>=u}
    return [key+(h,) for h in sorted(ranks|{18})]

learn(cap)
root=bound(())
heap=[(-root,())];finished=[];pruned=0;expanded=0
# Keep every rejected branch or link in the archive. A stopped frontier
# remains a valid cover; an unfinished node is never declared excluded.
log=[]
while heap and time.monotonic()-start<210:
    neg,key=heappop(heap)
    tighten=(expanded<300 or expanded%85==0) and len(duals)<275
    ub=min(-neg,bound(key,tighten))
    if ub<=B:
        pruned+=1
        continue
    if heap and ub < -heap[0][0]-1500:
        heappush(heap,(-ub,key))
        # Count re-prioritizations so LP scheduling cannot stall.
        expanded+=1
        continue
    if len(key)==len(order):
        finished.append((ub,key))
        if not heap or max(finished)[0]>=-heap[0][0]: break
        continue
    expanded+=1
    livechildren=0
    for child in children(key):
        h=min(ub,bound(child))
        if h>B:
            heappush(heap,(-h,child));livechildren+=1
        else: pruned+=1
    log.append([key,ub,livechildren])
    if len(heap)>40000: break
frontier=[(-neg,k) for neg,k in heap]+finished
upperbound=max([B]+[x for x,k in frontier])
print("Target rank-refined proper-slice LP: root upper",root,
      "after first-occupation branching",upperbound,"B",B,
      "expanded",len(log),"rejected children/nodes",pruned,
      "unresolved frontier",len(frontier),"rational duals",len(duals),flush=True)
print("Threshold order (0=left,1=reverse-complement; 18=absent)",order,
      "largest remaining bounds",sorted(frontier,reverse=True)[:5],flush=True)

# Search the difficult frontier using the actual seeds, rather than
# interpreting any feasible LP point as a clique. Take all compatible
# traces of a radius product in the branch and append the required seeds.
pmasks=[]
for r in range(9):
    t=8-r
    pmasks.append(tuple(bits((pre[2*r,arr]>=a+r)&
                             (k-pre[2*r+1,arr]<=t-b))
                        for (a,b,k),arr in zip(cells,ids)))
best=(B-2,4,())
attempted=0
for ub,key in sorted(frontier,reverse=True)[:1500]:
    v=masks(key)
    forced={seed(side,u,h) for (side,u),h in zip(order,key) if h!=18}
    loc=[position(t) for t in forced]
    assert all(l>=0 and ((v[l]>>j)&1) for l,j in loc)
    for r,pm in enumerate(pmasks):
        val=sum(wi*(x&y).bit_count() for wi,x,y in zip(w,v,pm))
        val+=sum(w[l] for l,j in loc if not ((pm[l]>>j)&1))
        if val>best[0]: best=val,r,key
        assert val<=ub
    attempted+=1
print("Actual searches",attempted,"best family weight/radius/thresholds",best)
with gzip.open(out/"search.json.gz","wt") as f:
    json.dump({"order":order,"denominator":DEN,"cells":cells,"rowtags":tags,
               "rows":rows,"rhs":rhs,"duals":[x[0] for x in duals],
               "expanded":log,"frontier":frontier,"B":B,"upper":upperbound},
              f,separators=(",",":"))
print("Archive",str(out),"seconds",round(time.monotonic()-start,1))
```
