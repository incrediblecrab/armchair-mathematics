```python
import itertools as it
import time
from collections import Counter
import numpy as np

# Odd variant. At q=9 compute the least UNIFORM cell capacity b <= 8
# that works on each support. A success scales to all q=3^a >= 9.
q, target = 9, 45
def margins(m):
    def generate(j, left, prefix):
        if j == 0:
            if left == 0:
                yield prefix
            return
        for diff in range(-(left//q), left//q+1):
            t = q*abs(diff)
            for u in range((left-t)//2+1):
                yield from generate(j-1, left-t-2*u,
                    prefix+(u+max(q*diff,0),u+max(-q*diff,0)))
    return np.array(sorted(generate(m,target,()),key=lambda x:(max(x),sum(v*v for v in x),x)),
                    dtype=np.int16)
R,C = margins(2),margins(3)
assert len(set(map(tuple,R)))==len(R) and len(set(map(tuple,C)))==len(C)
print("exact q=9 margin counts:",len(R),len(C),flush=True)

subs=sorted(range(1,63),key=lambda x:(min(x.bit_count(),6-x.bit_count()),x))
P=np.array([[(s>>j)&1 for j in range(6)] for s in subs],dtype=np.int16)
CS=P@C.T
def bitset(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
cmask=[[bitset(row<=k) for k in range(46)] for row in CS]
idx=[subs.index(1<<j) for j in range(6)]
full=(1<<len(C))-1
def feasible(M):
    rcap=M.sum(axis=1)
    ccap=M.sum(axis=0)
    z=full
    for j in range(6):
        z &= cmask[idx[j]][min(45,int(ccap[j]))]
    if not z:
        return False
    rr=R[(R<=rcap).all(axis=1)]
    if not len(rr):
        return False
    # Eliminate I from the cut system for each column subset K:
    # C(K) <= sum_i min(R_i,M(i,K)).
    mk=M@P.T
    caps=np.minimum(rr[:,:,None],mk[None,:,:]).sum(axis=1,dtype=np.int16)
    for row in caps.tolist():
        zz=z
        for masks,cap in zip(cmask,row):
            zz &= masks[cap]
            if not zz: break
        if zz: return True
    return False

# All 2^24 supports, modulo signed axis permutations on each side.
def signed_perms(m):
    return [tuple(2*i+((s>>j)&1)^b for j,i in enumerate(p) for b in (0,1))
            for p in it.permutations(range(m)) for s in range(1<<m)]
rp,cp=signed_perms(2),signed_perms(3)
assert len(set(rp))==8 and len(set(cp))==48
acts=list(it.product(rp,cp))
lut=np.empty((4,64,len(acts)),dtype=np.uint32)
for k,(u,v) in enumerate(acts):
    cc=[sum(((s>>j)&1)<<v[j] for j in range(6)) for s in range(64)]
    for i in range(4):
        lut[i,:,k]=np.array(cc,dtype=np.uint32)<<(6*u[i])
def orbit(n):
    return lut[0,n&63]|lut[1,(n>>6)&63]|lut[2,(n>>12)&63]|lut[3,n>>18]

# One only needs to scan row-canonical masks to find the full group orbits.
pairs=sorted((i<<6)|j for i in range(64) for j in range(i,64))
seen=np.zeros(1<<24,dtype=np.bool_)
levels=[[] for _ in range(25)]
for i,hi in enumerate(pairs):
    for lo in pairs[i:]:
        n=(hi<<12)|lo
        if not seen[n]:
            o=np.unique(orbit(n))
            assert int(o[0])==n
            levels[n.bit_count()].append((n,len(o)))
            seen[o]=True
assert seen.all()
del seen
print("support orbits:",[len(v) for v in levels],flush=True)

best=np.full(1<<24,9,dtype=np.uint8)
shifts=np.arange(24,dtype=np.uint32)
totalcalls=0
start=time.monotonic()
completed=0
for k in range(6,25):
    hist=Counter()
    for n,osize in levels[k]:
        lower=(45+k-1)//k
        b=int(best[[n^(1<<i) for i in range(24) if (n>>i)&1]].min())
        if b>lower:
            B=((n>>shifts)&1).astype(np.int16).reshape(4,6)
            # Monotone both in support and capacity; bisect only the gap
            # not already settled by an immediate proper subset.
            low,high=lower-1,b
            while high-low>1:
                mid=(low+high)//2
                totalcalls+=1
                if feasible(mid*B): high=mid
                else: low=mid
            b=high
        best[orbit(n)]=b
        hist[b]+=osize
    completed=k
    print("support size",k,"labelled counts by minimum cap (9=none <=8):",
          sorted(hist.items()),"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>165: break

# Vertices of total 85 with cap 8: ten 8s, one 5, all others zero.
# Check every marked position on every unresolved ten-cell orbit directly.
if completed>=10:
    unresolved=0
    bad=None
    for n,osize in levels[10]:
        if best[n]<=8: continue
        B=8*((n>>shifts)&1).astype(np.int16)
        for j in range(24):
            if (n>>j)&1: continue
            B[j]=5
            if not feasible(B.reshape(4,6)):
                unresolved+=osize
                if bad is None: bad=B.reshape(4,6).tolist()
            B[j]=0
    print("q=9 vertices failing:",unresolved,"out of",
          sum(s*14 for _,s in levels[10]),"first failure:",bad,flush=True)
print("uniform-cut queries:",totalcalls,"completed through size",completed)
```
