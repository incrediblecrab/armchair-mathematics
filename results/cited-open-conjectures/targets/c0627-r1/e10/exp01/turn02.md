```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

A = [(0,0,0),(0,1,1),(1,0,1),(1,1,0),(1,1,1)]
points = np.array([a+b for a in A for b in A],dtype=np.uint8)
def sums(P):
    x=np.zeros((1,6),dtype=np.uint8)
    for row in P:
        x=np.concatenate((x,x+row))
    return x
L,R=sums(points[:15]),sums(points[15:])
lw=np.array([i.bit_count() for i in range(len(L))],dtype=np.uint8)
rw=np.array([i.bit_count() for i in range(len(R))],dtype=np.uint8)
bits=np.array([1,2,4,8,16,32],dtype=np.uint8)

# P may omit the loss cell regardless of B_d. Record every P with
# length even and spatial sum divisible by four, including its carry.
ps,pc,pw=[],[],[]
for h,r in enumerate(R):
    Z=L+r
    w=lw+rw[h]
    ix=np.flatnonzero(((Z%4)==0).all(axis=1)&(w%2==0)&(w<=18))
    ps.extend((ix+(h<<15)).tolist())
    pc.extend(((Z[ix]//4%2)@bits).tolist())
    pw.extend(w[ix].tolist())
ps=np.array(ps,dtype=np.uint32)
pc=np.array(pc,dtype=np.uint8)
pw=np.array(pw,dtype=np.uint8)
print("global divided-by-4 P histogram",sorted(Counter(pw.tolist()).items()))

# Enumerate 18-cell P supports up to the exact symmetries preserving A.
perms=[(0,)+p+(4,) for p in permutations((1,2,3))]
group=[]
for a in perms:
    for b in perms:
        for tr in (0,1):
            group.append([1<<(5*b[j]+a[i] if tr else 5*a[i]+b[j])
                          for i in range(5) for j in range(5)])
full=(1<<25)-1
seen=set()
reps=[]
for holes in combinations(range(25),7):
    m=sum(1<<i for i in holes)
    if m in seen: continue
    orbit={sum(T[i] for i in holes) for T in group}
    seen.update(orbit)
    reps.append((m,len(orbit)))
print("18-cell representatives, labeled",len(reps),sum(n for _,n in reps))
sizes=list(range(0,19,2))
ranges={p:Counter() for p in sizes}
empty=Counter()
patterns=Counter()
extreme=[]
for m,n in reps:
    ix=(ps&m)==0
    sig=np.bincount((64*pw[ix].astype(int)+pc[ix]),minlength=19*64).reshape(19,64)>0
    counts=tuple(int(sig[p].sum()) for p in sizes)
    for p,c in zip(sizes,counts): ranges[p][c]+=n
    empty[tuple(p for p,c in zip(sizes,counts) if c==0)]+=n
    patterns[tuple(p for p in sizes if sig[p,0])]+=n
    extreme.append((sum(counts),counts,full^m))
print("p: min, max distinct carries, labeled D with no carry")
for p in sizes:
    print(p,min(ranges[p]),max(ranges[p]),ranges[p][0])
print("exact zero-carry length patterns",patterns)
print("least total carry options",min(extreme))

# Separate exact test: which (S,B) assignments are certified by a
# quarter-profile using only U,V? X=4*1_F + 8*1_K, with F subset V,
# K subset U, sum |F|+2|K|=24. For t=7 V=S, and losing any half
# unit leaves ALL of these packets available. Test representative
# difficult U's, exhaustively over every compatible V for each.
from math import comb
from itertools import chain
def packets(U):
    u=list(U)
    Z=sums(points[u])
    return {(i.bit_count(),int((z%2)@bits)) for i,z in enumerate(Z)}
def test7(U):
    opts=packets(U)
    accepted=[]
    for h,r in enumerate(R):
        w=lw+rw[h]
        Z=L+r
        ix=np.flatnonzero((w>=10)&(w<=19)&(w%2==0)&((Z%2)==0).all(axis=1))
        c=(Z[ix]//2%2)@bits
        good=np.fromiter(((int((24-int(w[i]))//2),int(y)) in opts for i,y in zip(ix,c)),bool,count=len(ix))
        accepted.extend((ix[good]+(h<<15)).tolist())
    # Only the 18 cells outside U vary. Zeta transform finds every
    # 12-cell addition that contains one of the permissible F\U.
    other=[i for i in range(25) if i not in U]
    a=np.array(accepted,dtype=np.uint32)
    compact=np.zeros(len(a),dtype=np.uint32)
    for j,i in enumerate(other): compact|=((a>>i)&1)<<j
    ok=np.zeros(1<<18,dtype=bool); ok[compact]=True
    for j in range(18):
        b=ok.reshape(-1,2,1<<j); b[:,1]|=b[:,0]
    hits=sum(bool(ok[sum(1<<i for i in z)]) for z in combinations(range(18),12))
    print("U",U,"quarter witnesses cover",hits,"of",comb(18,12),"all loss locations")
for U in ([0,1,2,5,6,10,20],[0,1,2,3,5,6,7],[0,1,2,3,4,5,10]):
    test7(U)
```
