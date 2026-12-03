```python
import time, random
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import accumulate, combinations, combinations_with_replacement
from operator import add, or_
import numpy as np

start = time.monotonic()
def elapsed():
    return round(time.monotonic()-start, 1)
def plus(a,b):
    return bytes(map(add,a,b))

@lru_cache(maxsize=60000)
def rowopts(u,d):
    r=len(u)
    t=d-u[-1]
    if t<0 or t>u[0]-u[-1]:
        return ()
    out=[]
    x=[0]*r
    x[-1]=u[-1]
    def gen(j,left):
        if j==r-1:
            if left==0:
                out.append((tuple(u[k]-x[k] for k in range(r-1)),
                            bytes(x),tuple(accumulate(x))))
            return
        for a in range(max(0,left-u[j+1]+u[-1]),min(left,u[j]-u[j+1])+1):
            x[j]=a
            gen(j+1,left-a)
    gen(0,t)
    return tuple(out)

def lr(l,m,n,cap,points=False):
    d=tuple(b-a for a,b in zip(l,n))
    if min(d)<0 or sum(d)!=sum(m):
        return [] if points else 0
    pref=tuple(accumulate(d))
    rows=[None]*len(d)
    out=[]
    def visit(i,u,below):
        if i<0:
            if points:
                out.append(b''.join(rows))
            return 1
        g=l[i]-l[i+1] if below else 0
        if below and below[0]>g:
            return 0
        s=0
        for j in range(i):
            s+=u[j]
            if s<pref[j]:
                return 0
        need=tuple(below[k+1]-g for k in range(i)) if below else ()
        count=0
        for prev,w,c in rowopts(u,d[i]):
            if any(c[k]<y for k,y in enumerate(need)):
                continue
            rows[i]=w
            count+=rec(i-1,prev,c)
            if (len(out) if points else count)>=cap:
                return cap
        return count
    rec=visit if points else lru_cache(None)(visit)
    val=rec(len(d)-1,tuple(m),())
    if not points:
        rec.cache_clear()
    return out if points else val

def fb(b,cap,points=False):
    return lr(b[:8],b[8:16],b[16:],cap,points)
def deficits(b):
    return tuple(accumulate(b[i]+b[8+i]-b[16+i] for i in range(7)))
def walls(b):
    return tuple(sum((b[j+i]>b[j+i+1])<<i for i in range(7)) for j in (0,8,16))
C=[sum(not(m&((1<<j)-(1<<i))) for i in range(8) for j in range(i+1,8))
   for m in range(128)]
def bits(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
def arr(x):
    return np.frombuffer(x,dtype=np.uint8).astype(np.int16)

R=sorted({bytes([int(i<a) for i in range(8)]+[int(i<b) for i in range(8)]
                +[int(i<k)+int(i<a+b-k) for i in range(8)])
          for a in range(8) for b in range(8) if a+b
          for k in range(max(0,a+b-8),min(a,b)+1)})
normals=[]
for r in range(1,8):
    S=list(combinations(range(8),r))
    P={s:tuple(reversed([u-i for i,u in enumerate(s)])) for s in S}
    by=defaultdict(list)
    for s in S:
        by[sum(P[s])].append(s)
    for i in S:
        for j in S:
            for k in by[sum(P[i])+sum(P[j])]:
                if lr(P[i],P[j],P[k],2)==1:
                    h=np.zeros(24,dtype=np.int16)
                    h[list(i)]=1
                    h[[8+t for t in j]]=1
                    h[[16+t for t in k]]=-1
                    normals.append(h)
T=np.array(normals)
assert len(T)==8499
RM=[]
for b in R:
    s=T@arr(b)
    assert min(s)>=0
    RM.append((bits(s==0),bits(s==1)))

rng=random.Random(826041)
zero=[i for i,b in enumerate(R) if deficits(b)[1]==0]
one=[i for i,b in enumerate(R) if deficits(b)[1]==1]
cat={}
levels=defaultdict(list)
seen=set()
def seed(b,ids):
    if b in seen:
        return
    seen.add(b)
    pts=fb(b,3,True)
    if len(pts)!=2:
        return
    p,q=sorted(pts)
    v=bytes(y-x+64 for x,y in zip(p,q))
    assert np.gcd.reduce(np.abs(arr(v)-64))==1
    cat[b]=(v,p,ids)
    levels[len(ids)].append(b)

for i in zero:
    for j in one:
        seed(plus(R[i],R[j]),(i,j))
for depth in range(3,8):
    parents=levels[depth-1]
    slots=len(parents)*len(zero)
    for h in rng.sample(range(slots),min(slots,35000)):
        a=parents[h//len(zero)]
        j=zero[h%len(zero)]
        seed(plus(a,R[j]),cat[a][2]+(j,))
print("catalog",len(cat),"by depth",[len(levels[k]) for k in range(2,8)],
      "seconds",elapsed(),flush=True)
assert len(cat)==75276
del levels,seen

groups=defaultdict(list)
for b,(v,p,ids) in cat.items():
    z,o=RM[ids[0]]
    for j in ids[1:]:
        zz,oo=RM[j]
        z,o=z&zz,(z&oo)|(o&zz)
    groups[v].append((b,z,z|o,walls(b),deficits(b)))

sums={}
def screen():
    total=eta=wall=residual=diagonal=0
    for g in groups.values():
        for i,(a,z,w,wa,da) in enumerate(g):
            total+=i+1
            for j in range(i+1):
                b,zz,ww,wb,db=g[j]
                if z&ww or w&zz:
                    continue
                # delta_2=2 gives the opposite inequality eta<=2.
                eta+=1
                cs=tuple(C[k|l] for k,l in zip(wa,wb))
                if sum(cs)>13 or max(cs)>9:
                    continue
                wall+=1
                ds=tuple(map(add,da,db))
                assert ds[1]==2 and min(ds)>=2
                if max(ds)<4 or len(set(ds))==1:
                    continue
                residual+=1
                diagonal+=i==j
                sums.setdefault(plus(a,b),(a,b))
    return total,eta,wall,residual,diagonal
print("all unordered pairs including repeats / eta2 / walls / deficits / residual diagonal",
      screen(),"distinct residual sums",len(sums),"seconds",elapsed(),flush=True)
del groups

# At the midpoint H+v, test all hive-coordinate perturbations of L1 norm <=3.
# In triangular row multiplicities a hive unit is one adjacent 2-by-2 switch.
ij=[(i,j) for i in range(8) for j in range(i+1)]
idx={t:k for k,t in enumerate(ij)}
def slack(l,n):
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

U=[]
coords=[(i,j) for i in range(1,7) for j in range(i)]
for i,j in coords:
    x=np.zeros(36,dtype=np.int16)
    for (r,c),sg in [((i,j),1),((i,j+1),-1),((i+1,j),-1),((i+1,j+1),1)]:
        x[idx[r,c]]=sg
    U.append(x)
U=np.array(U)
D=np.array([slack([0]*8,u) for u in U])
assert np.abs(D).max()==1
E=np.stack([u for d in D for u in (d,-d)])
effects=[np.zeros(D.shape[1],dtype=np.int16)]
for k in (1,2,3):
    for ids in combinations_with_replacement(range(42),k):
        if any((j^1) in ids for j in ids):
            continue
        effects.append(sum((E[j] for j in ids[1:]),E[ids[0]]))
effects=np.array(effects)
bad=[[bits(col < -s) for s in range(3)] for col in effects.T]
print("distinct midpoint perturbations",len(effects),flush=True)

@lru_cache(None)
def direction(v):
    x=arr(v)-64
    coeff=np.array([sum(int(x[k]) for k,(r,c) in enumerate(ij) if r<=i and c<=j)
                    for i,j in coords])
    assert np.array_equal(coeff@U,x)
    return slack([0]*8,x),int(np.abs(coeff).sum())
@lru_cache(None)
def mid2(b):
    v,p,_=cat[b]
    return 2*slack(b[:8],p)+direction(v)[0]

queue=[]
hist=Counter()
for B,(a,b) in sums.items():
    s=mid2(a)+mid2(b)
    assert s.min()>=0 and not (s%2).any()
    s=(s//2).tolist()
    forbidden=reduce(or_,(bad[k][t] for k,t in enumerate(s) if t<3),0)
    # The two known endpoints outside this ball are additional witnesses.
    lb=len(effects)-forbidden.bit_count()+2*(direction(cat[a][0])[1]>3)
    assert lb>=3
    hist[lb]+=1
    queue.append((lb,B,a,b))
queue.sort()
print("certified fourth at midpoint ball",sum(n for h,n in hist.items() if h>=4),
      "of",len(queue),"smallest lower bounds",sorted(hist.items())[:12],
      "seconds",elapsed(),flush=True)

# Give priority to every possible base-three case. Then compute the minimum
# using the local certificates and exact capped tableau DP, as time allows.
best=None
ties=0
winner=None
checked=0
for lb,B,a,b in queue:
    if best is not None and lb>best:
        break
    if elapsed()>271:
        break
    cap=best+1 if best is not None else 10001
    val=fb(B,cap)
    checked+=1
    assert val>=min(lb,cap)
    if val==cap:
        continue
    if best is None or val<best:
        best=val
        ties=0
        winner=(B,a,b)
    if val==best:
        ties+=1
    if val==3:
        pts=fb(B,4,True)
        v=arr(cat[a][0])-64
        H=arr(plus(cat[a][1],cat[b][1]))
        assert set(pts)=={(H+t*v).astype(np.uint8).tobytes() for t in range(3)}
        two=fb(plus(B,B),7,True)
        print("EXACT THREE",list(B),"summands",list(a),list(b),
              "base arrays",[x.hex() for x in pts],
              "doubled arrays, cap 7",[x.hex() for x in two],flush=True)
        if len(two)>=7:
            break
nextlb=queue[checked][0] if checked<len(queue) else None
print("DP checked",checked,"best exact count seen",best,"ties seen",ties,
      "next lower bound",nextlb,"seconds",elapsed(),flush=True)
if winner:
    B,a,b=winner
    print("first best [lambda | mu | nu]",list(B),"summands",list(a),list(b),
          "eta",int((T@arr(B)).min()),"costs",[C[m] for m in walls(B)],
          "deficits",deficits(B),"segment direction",(arr(cat[a][0])-64).tolist(),flush=True)
```
