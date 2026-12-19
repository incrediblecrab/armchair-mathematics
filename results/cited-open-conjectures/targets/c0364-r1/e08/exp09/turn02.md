```python
from pathlib import Path
import pickle, time, sys
from collections import defaultdict, Counter
from itertools import accumulate
from math import gcd

work = Path("/tmp/lr8matched_w5le3wip")
sys.path.insert(0, str(work))
from matched import *
with (work/"catalog.pkl").open("rb") as f:
    R, cat = pickle.load(f)

start = time.monotonic()
T = horn()
RM = raymasks(R,T)
C = [cost(i) for i in range(128)]
groups = defaultdict(list)
for b,(v,p,ids) in cat.items():
    z,o = RM[ids[0]]
    for j in ids[1:]:
        zz,oo = RM[j]
        z,o = z&zz,(z&oo)|(o&zz)
    groups[v].append((b,z,z|o,walls(b),deficits(b)))

sums = {}
eta_pairs = wall_pairs = residual_pairs = all_pairs = 0
for v,g in groups.items():
    all_pairs += len(g)*(len(g)-1)//2
    for i,(a,z,w,wa,da) in enumerate(g):
        for j in range(i):
            b,zz,ww,wb,db = g[j]
            if z&ww or w&zz:
                continue
            eta_pairs += 1
            cs = tuple(C[k|l] for k,l in zip(wa,wb))
            if sum(cs)>13 or max(cs)>9:
                continue
            wall_pairs += 1
            ds = tuple(map(add,da,db))
            assert ds[1]==2 and min(ds)>=2
            if max(ds)<4 or len(set(ds))==1:
                continue
            residual_pairs += 1
            B=plus(a,b)
            if B not in sums:
                sums[B]=(a,b)
with (work/"exhaustive_sums.pkl").open("wb") as f:
    pickle.dump(sums,f,protocol=5)
print("exhaustive distinct-summand pairs",all_pairs,"exact eta=2",eta_pairs,
      "also walls",wall_pairs,"also deficits",residual_pairs,
      "distinct residual sums",len(sums),"elapsed",round(time.monotonic()-start,1),flush=True)

# The 21 integer coordinates are double prefix sums of row multiplicities.
# Their unit changes are adjacent 2-by-2 switches in the triangular array.
ij=[(i,j) for i in range(8) for j in range(i+1)]
idx={t:k for k,t in enumerate(ij)}
def slacks(l,n):
    x=lambda i,j: int(n[idx[i,j]]) if (i,j) in idx else 0
    s=list(map(int,n))
    for i in range(1,8):
        for j in range(i+1):
            s.append(l[i-1]-l[i]+sum(x(i-1,t) for t in range(j))
                     -sum(x(i,t) for t in range(j+1)))
    for i in range(1,8):
        for j in range(1,i+1):
            s.append(sum(x(k,j-1)-x(k,j) for k in range(i))-x(i,j))
    return np.array(s,dtype=np.int16)

units=[]
for i in range(1,7):
    for j in range(i):
        d=np.zeros(36,dtype=np.int16)
        for t,sg in [((i,j),1),((i,j+1),-1),((i+1,j),-1),((i+1,j+1),1)]:
            d[idx[t]]=sg
        units.append(d)
U=np.array(units)
D=np.array([slacks([0]*8,u) for u in U])
assert len(U)==21 and np.abs(D).max()==1
# Exact batched lower bound: count H,H+-v plus H+-unit, removing duplicates.
def arr(b):
    return np.frombuffer(b,dtype=np.uint8).astype(np.int16)
base_slack={}
mid_slack={}
def sm(b):
    if b not in mid_slack:
        v,p,_=cat[b]
        s=slacks(b[:8],p)
        if v not in base_slack:
            base_slack[v]=slacks([0]*8,arr(v)-64)
        mid_slack[b]=2*s+base_slack[v]
        assert mid_slack[b].min()>=0
    return mid_slack[b]
unit_keys={tuple(u) for u in U}|{tuple(-u) for u in U}
overlap={v:2*int(tuple(arr(v)-64) in unit_keys) for v in groups}
items=list(sums.items())
bounds=Counter()
queue=[]
for k in range(0,len(items),256):
    chunk=items[k:k+256]
    S=np.array([(sm(a)+sm(b))//2 for _,(a,b) in chunk])
    assert np.all(S>=0)
    tight=(S==0).astype(np.int16)
    nd=(tight@(D<0).astype(np.int16).T==0).sum(axis=1)
    nd+=(tight@(D>0).astype(np.int16).T==0).sum(axis=1)
    for (B,(a,b)),cnt in zip(chunk,nd):
        lb=3+int(cnt)-overlap[cat[a][0]]
        bounds[lb]+=1
        queue.append((lb,B,a,b))
print("one-unit midpoint lower bounds",sorted(bounds.items()),"elapsed",round(time.monotonic()-start,1),flush=True)

# Compute the exact minimum by branch-and-bound: never discard a boundary
# unless its certified lower bound exceeds the incumbent or its count does.
queue.sort()
with (work/"bound_queue.pkl").open("wb") as f:
    pickle.dump(queue,f,protocol=5)
best=None
winners=[]
checked=0
for lb,B,a,b in queue:
    if best is not None and lb>best:
        break
    if time.monotonic()-start>267:
        break
    pts=fb(B,(best+1) if best is not None else 129)
    checked+=1
    if best is None and len(pts)==129:
        continue
    if best is None or len(pts)<best:
        best=len(pts)
        winners=[]
    if len(pts)==best:
        winners.append((B,a,b))
        if best==3:
            H=plus(cat[a][1],cat[b][1])
            v=arr(cat[a][0])-64
            assert set(pts)=={(arr(H)+t*v).astype(np.uint8).tobytes() for t in range(3)}
            two=fb(plus(B,B),7)
            print("base-three sum",list(B),"doubled cap7",len(two),flush=True)
            if len(two)>=7:
                break
print("exact-count branch-and-bound",checked,"of",len(queue),"best",best,
      "unprocessed minimum lower bound",queue[checked][0] if checked<len(queue) else None,
      "ties seen",len(winners),flush=True)
if winners:
    B,a,b=winners[0]
    print("first minimizer seen",list(B),"summands",list(a),list(b),
          "deficits",deficits(B),"costs",[C[m] for m in walls(B)],flush=True)
with (work/"minstate.pkl").open("wb") as f:
    pickle.dump((checked,best,winners),f,protocol=5)
print("elapsed",round(time.monotonic()-start,1),flush=True)
```
