```python
from math import comb
from time import monotonic
from heapq import heappush, heappop
import hashlib, struct, zlib
import numpy as np

start = monotonic()
n, full, target = 17, 131071, 17299
pc = np.fromiter((i.bit_count() for i in range(full+1)), np.int16)
K = lambda m: (1 << (m%2))*sum(comb(m-m%2,j) for j in range((m-m%2)//2+1,m-m%2+1))
P = max(K(m)*K(n-m) for m in range(2,16))
assert P+1 == target
N = 9*8192
ids = np.arange(N,dtype=np.int32)
l,r = ids%9//3,ids%3
rep = ((ids//9)<<2) | ((1<<l)-1) | (((1<<r)-1)<<15)
w = (1+(l==1).astype(int))*(1+(r==1).astype(int))
rev = np.fromiter((int(f"{full^i:017b}"[::-1],2) for i in range(full+1)),np.int32)
def pid(a): return 9*((a>>2)&8191)+3*pc[a&3]+pc[a>>15]
dual = pid(rev[rep])
assert np.array_equal(dual[dual],ids)
h = pid((full^rep)|(rep&-rep))
cuts = (*range(2,16),17)
pref = np.array([pc[rep&((1<<k)-1)] for k in cuts],dtype=np.int8).T.copy()
ok = np.any(pref>pref[h],axis=1)
live = ids[ok&ok[dual]]
known = (pc[rep&255]>=5)&(pc[rep>>9]<=3)
assert w[known].sum()==P and w[live].sum()==43556
def bits(v): return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

# The down/left cone on zeroes is the up/left cone after reverse-complement.
# If U[a] is false, every profile dominated by a is excluded from F.
# If U[a] is true, the partner clause makes U[h[a]] false.
# Both branches are therefore valid even without maximal-side equalities.
class Layout:
    def __init__(self,slots):
        self.slots=np.array(slots,np.int32)
        self.all=(1<<len(slots))-1
        self.tabs=[]
        for s in (self.slots,dual[self.slots]):
            self.tabs.append([[bits(pref[s,j]<=t) for t in range(k+1)]
                              for j,k in enumerate(cuts)])
    def cone(self,a,side):
        b=self.all
        for table,t in zip(self.tabs[side],pref[a]):
            b &= table[t]
        return b
    def conflict(self,i):
        return self.cone(h[i],0)|self.cone(h[dual[i]],1)

# Each occurrence is one unit of the integer PB objective. A group of
# pairwise incompatible occurrences contributes at most one. Two copies of
# the same profile are NOT incompatible and must go in different groups.
init=Layout(np.repeat(live,w[live]))
degree=np.zeros(N,np.int32)
for i in live: degree[i]=init.conflict(i).bit_count()
del init
orderings = [
    np.lexsort((live,degree[live])),
    np.lexsort((live,degree[live],~known[live])),
    np.lexsort((live,~known[live],degree[live])),
    np.lexsort((dual[live],degree[live],known[live])),
]
best=None
for mode,order in enumerate(orderings):
    arr=np.repeat(live[order],w[live[order]])
    L=Layout(arr)
    free=L.all
    groups=[]
    while free:
        avail=free
        group=[]
        while avail:
            bit=avail&-avail
            i=int(arr[bit.bit_length()-1])
            group.append(i)
            free^=bit
            avail &= L.conflict(i)&free
        groups.append(group)
    print("verified-form unit clique cover",mode,"upper",len(groups),
          "max group",max(map(len,groups)),flush=True)
    if best is None or len(groups)<len(best): best=groups
del groups,L

# Independently verify the chosen PB cut packing against block-end prefix
# comparisons, without using the bit masks used by the greedy routine.
flat=np.array([i for g in best for i in g],np.int32)
assert np.array_equal(np.bincount(flat,minlength=N),np.where(ok&ok[dual],w,0))
for d in range(1,max(map(len,best))):
    a=np.array([g[j] for g in best for j in range(len(g)-d)],np.int32)
    b=np.array([g[j+d] for g in best for j in range(len(g)-d)],np.int32)
    assert np.all(a!=b)
    assert np.all(np.all(pref[b]<=pref[h[a]],axis=1) |
                  np.all(pref[dual[b]]<=pref[h[dual[a]]],axis=1))
L=Layout(flat)
sz=np.array(list(map(len,best)),np.int32)
ends=np.repeat(sz.cumsum(),sz)
pos=np.arange(len(flat))
anchors=bits(pos==np.repeat(sz.cumsum()-sz,sz))
fold=[(d,bits(pos+d<ends)) for d in (1<<j for j in range(int(sz.max()).bit_length()))
      if d<int(sz.max())]
def upper(x):
    for d,valid in fold: x |= (x>>d)&valid
    return (x&anchors).bit_count()
assert upper(L.all)==len(best) and upper(bits(known[flat]))==P
print("checked packing",len(best),"SHA256 of uint32 little-endian sizes then profile IDs",
      hashlib.sha256(sz.astype("<u4").tobytes()+flat.astype("<u4").tobytes()).hexdigest(),
      "elapsed",round(monotonic()-start,2),flush=True)

# Select PB branching literals only; this list places no restriction on
# families. Probe diversity: keep several best by middle walk shape and
# rank, including probes whose two child bounds are quite asymmetric.
pool={}
for a in ids[ok & ok[h]]:
    b=int(h[a])
    for side in (0,1):
        m0,m1=L.cone(a,side),L.cone(b,side)
        if not (m0 and m1): continue
        loss0=len(best)-upper(L.all^m0)
        loss1=len(best)-upper(L.all^m1)
        p=pref[a]
        key=(side,int(p[2]),int(p[6]),int(p[10]),int(p[-1]))
        score=(min(loss0,loss1)*6+max(loss0,loss1),min(loss0,loss1),-int(a))
        if key not in pool or score>pool[key][0]:
            pool[key]=(score,int(a),side)
items=sorted(pool.values(),reverse=True)
probes=[]
seen=set()
for _,a,side in items:
    if (side,a) in seen: continue
    seen.add((side,a))
    probes.append((side,a,L.all^L.cone(a,side),L.all^L.cone(int(h[a]),side)))
print("distinct probes",len(probes),"elapsed",round(monotonic()-start,2),flush=True)

# Best-first splitting retains a valid global upper bound even at timeout.
# Every closed leaf has an exact packing bound. If all close, replay and
# emit the complete certificate rather than treating solver status as proof.
root=upper(L.all)
heap=[(-root,0,0,L.all)]
tree={}
serial=0
closed=0
splits=0
for checkpoint in (1,8,64,256,1024,4096,16384,65536):
    while heap and splits<checkpoint and monotonic()-start<246:
        neg,node,depth,E=heappop(heap)
        cur=-neg
        winning=None
        # Probe both sides deeply at the top. At lower levels, use an
        # inexpensive mass-loss screen before computing the packing bounds.
        if depth<3:
            candidates=range(len(probes))
        else:
            screened=[]
            for j,(_,_,m0,m1) in enumerate(probes):
                u=(E&m0).bit_count()
                v=(E&m1).bit_count()
                heappush(screened,(-(5*max(u,v)+min(u,v)),j))
                if len(screened)>42: heappop(screened)
            candidates=[j for _,j in screened]
        for j in candidates:
            side,a,m0,m1=probes[j]
            e0,e1=E&m0,E&m1
            if e0==E or e1==E: continue
            z0,z1=upper(e0),upper(e1)
            key=(max(z0,z1),min(z0,z1),max(e0.bit_count(),e1.bit_count()),j)
            if winning is None or key<winning[0]: winning=(key,j,e0,e1,z0,z1)
        if winning is None:
            heappush(heap,(neg,node,depth,E))
            break
        _,j,e0,e1,z0,z1=winning
        tree[node]=(j,serial+1,serial+2)
        for e,z in ((e0,z0),(e1,z1)):
            serial+=1
            if z>=target: heappush(heap,(-z,serial,depth+1,e))
            else: closed+=1
        splits+=1
    print("splits, closed, frontier, global upper, seconds:",splits,closed,len(heap),
          max(P,-heap[0][0]) if heap else P,round(monotonic()-start,2),flush=True)
    if not heap or monotonic()-start>=246 or splits<checkpoint: break
if not heap:
    import base64
    cert=bytearray()
    def replay(node,E):
        if node not in tree:
            assert upper(E)<target
            cert.extend(struct.pack("<I",0))
            return
        j,x,y=tree[node]
        side,a,_,_=probes[j]
        cert.extend(struct.pack("<I",1+2*a+side))
        replay(x,E&~L.cone(a,side))
        replay(y,E&~L.cone(int(h[a]),side))
    replay(0,L.all)
    print("UNSAT checked; preorder proof (zlib/base85 little-endian uint32; 0=leaf):",
          base64.b85encode(zlib.compress(cert,9)).decode(),flush=True)
else:
    print("Unresolved frontier; no counterexample or exclusion.",flush=True)
```
