```python
from pathlib import Path
import tempfile, time, pickle, random
from collections import defaultdict, Counter
from itertools import combinations, combinations_with_replacement, accumulate
from operator import add
import numpy as np

work = Path(tempfile.mkdtemp(prefix="lr8matched_"))
print("workspace", work, flush=True)
src = r'''
from functools import lru_cache
from itertools import accumulate, combinations
from operator import add
import numpy as np

def plus(a,b):
    return bytes(map(add,a,b))

@lru_cache(maxsize=60000)
def rowopts(u,d):
    # u is the content through the current row. The previous content
    # must interlace u (equivalent to ballot in reverse-row reading).
    r=len(u)
    t=d-u[-1]
    if t<0 or t>u[0]-u[-1]:
        return ()
    out=[]
    x=[0]*r
    x[-1]=u[-1]
    def gen(j,left):
        if j==r-1:
            if not left:
                w=bytes(x)
                out.append((tuple(u[k]-x[k] for k in range(r-1)),
                            w,tuple(accumulate(x))))
            return
        for a in range(max(0,left-u[j+1]+u[-1]),
                       min(left,u[j]-u[j+1])+1):
            x[j]=a
            gen(j+1,left-a)
    gen(0,t)
    return tuple(out)

def fiber(l,m,n,cap):
    # Output row multiplicities N_11,N_21,N_22,... in triangular order.
    size=len(m)
    d=[b-a for a,b in zip(l,n)]
    if min(d)<0 or sum(d)!=sum(m):
        return []
    out=[]
    rows=[None]*size
    def rec(i,u,below):
        if i<0:
            out.append(b''.join(rows))
            return len(out)>=cap
        if below is not None:
            g=l[i]-l[i+1]
            if below[0]>g:
                return False
            need=tuple(below[k+1]-g for k in range(i))
        for prev,w,c in rowopts(u,d[i]):
            if below is not None and any(c[k]<need[k] for k in range(i)):
                continue
            rows[i]=w
            if rec(i-1,prev,c):
                return True
        return False
    rec(size-1,tuple(m),None)
    return out

def fb(b,cap):
    return fiber(b[:8],b[8:16],b[16:],cap)

def deficits(b):
    return tuple(accumulate(b[i]+b[8+i]-b[16+i] for i in range(7)))

def walls(b):
    return tuple(sum((b[j+i]>b[j+i+1])<<i for i in range(7))
                 for j in (0,8,16))

def cost(mask):
    return sum(1 for i in range(8) for j in range(i+1,8)
               if not mask & ((1<<j)-(1<<i)))

def rays():
    out=set()
    for a in range(8):
        for b in range(8):
            if a+b==0:
                continue
            for k in range(max(0,a+b-8),min(a,b)+1):
                out.add(bytes([int(i<a) for i in range(8)]
                              +[int(i<b) for i in range(8)]
                              +[int(i<k)+int(i<a+b-k) for i in range(8)]))
    return sorted(out)

def horn():
    normals=[]
    for r in range(1,8):
        S=list(combinations(range(8),r))
        P={s:tuple(reversed([u-i for i,u in enumerate(s)])) for s in S}
        by={}
        for s in S:
            by.setdefault(sum(P[s]),[]).append(s)
        for i in S:
            for j in S:
                for k in by.get(sum(P[i])+sum(P[j]),()):
                    if len(fiber(P[i],P[j],P[k],2))==1:
                        h=np.zeros(24,dtype=np.int16)
                        h[list(i)]=1
                        h[[8+t for t in j]]=1
                        h[[16+t for t in k]]=-1
                        normals.append(h)
    return np.array(normals)

def bitmask(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def raymasks(R,T):
    out=[]
    for b in R:
        s=T@np.frombuffer(b,dtype=np.uint8).astype(np.int16)
        assert s.min()>=0
        out.append((bitmask(s==0),bitmask(s==1)))
    return out
'''
(work/"matched.py").write_text(src)
exec(src)
start=time.monotonic()
R=rays()
T=horn()
print("Horn normals",len(T),"Pieri rays",len(R),flush=True)
assert len(T)==8499
RM=raymasks(R,T)
RD=[deficits(b)[1] for b in R]
zero=[i for i,a in enumerate(RD) if a==0]
one=[i for i,a in enumerate(RD) if a==1]
rng=random.Random(826041)
cat={}
seen=set()
levels=defaultdict(list)

def try_seed(b,ids):
    if b in seen:
        return
    seen.add(b)
    pts=fb(b,3)
    if len(pts)!=2:
        return
    p,q=sorted(pts)
    v=bytes(y-x+64 for x,y in zip(p,q))
    cat[b]=(v,p,ids)
    levels[len(ids)].append(b)

for i in zero:
    for j in one:
        try_seed(plus(R[i],R[j]),(i,j))
print("two-ray seeds",len(levels[2]),"distinct boundaries tried",len(seen),flush=True)

for depth in range(3,8):
    parents=levels[depth-1]
    slots=len(parents)*len(zero)
    if not slots:
        break
    before=len(seen)
    for it,h in enumerate(rng.sample(range(slots),min(slots,35000))):
        if it%256==0 and time.monotonic()-start>145:
            break
        a=parents[h//len(zero)]
        j=zero[h%len(zero)]
        try_seed(plus(a,R[j]),cat[a][2]+(j,))
    print("rays",depth,"new boundaries tried",len(seen)-before,
          "exact two",len(levels[depth]),flush=True)
    if time.monotonic()-start>145:
        break

groups=defaultdict(list)
meta={}
for b,(v,p,ids) in cat.items():
    groups[v].append(b)
    z,o=RM[ids[0]]
    for i in ids[1:]:
        zz,oo=RM[i]
        z,o=z&zz,(z&oo)|(o&zz)
    meta[b]=(z,o,walls(b),deficits(b))
C=[cost(m) for m in range(128)]
G=[g for g in groups.values() if len(g)>=2]
npairs=sum(len(g)*(len(g)-1)//2 for g in G)
print("fibers",len(cat),"directions",len(groups),"distinct-summand pairs",npairs,
      "largest groups",sorted(map(len,G),reverse=True)[:8],flush=True)
with (work/"catalog.pkl").open("wb") as f:
    pickle.dump((R,cat),f,protocol=5)

def pairs():
    if npairs<=1500000:
        for g in G:
            yield from combinations(g,2)
    elif G:
        # Draw one summand uniformly from non-singleton groups, then its partner.
        anchors=[(g,i) for g in G for i in range(len(g))]
        for _ in range(1500000):
            g,i=rng.choice(anchors)
            j=rng.randrange(len(g)-1)
            yield g[i],g[j+(j>=i)]

stats=Counter()
tested=set()
hit=[]
example=None
for a,b in pairs():
    stats["matched draws"]+=1
    if stats["matched draws"]%1024==0 and time.monotonic()-start>253:
        break
    za,oa,wa,da=meta[a]
    zb,ob,wb,db=meta[b]
    cs=[C[i|j] for i,j in zip(wa,wb)]
    if max(cs)>9 or sum(cs)>13:
        continue
    stats["wall pass"]+=1
    ds=tuple(map(add,da,db))
    if min(ds)<2 or max(ds)<4 or len(set(ds))==1:
        continue
    stats["deficit pass"]+=1
    if (za&(zb|ob)) or (oa&zb):
        continue
    stats["eta=2 pass"]+=1
    B=plus(a,b)
    if B in tested:
        continue
    tested.add(B)
    pts=fb(B,4)
    v,p,_=cat[a]
    H=plus(p,cat[b][1])
    line={bytes(x+t*(y-64) for x,y in zip(H,v)) for t in range(3)}
    assert len(pts)>=3
    if len(pts)==3:
        assert set(pts)==line
        two=fb(plus(B,B),7)
        hit.append((a,b,B,v,H,two))
        print("EXACT THREE",list(B),"doubled count (cap 7)",len(two),flush=True)
        if len(two)>=7:
            break
    elif example is None:
        example=(a,b,B,pts,cs,ds)
print("funnel",dict(stats),"distinct sum boundaries enumerated",len(tested),
      "exactly three",len(hit),flush=True)
if example:
    a,b,B,pts,cs,ds=example
    print("first four-witness sum; summands [lambda|mu|nu]",list(a),list(b),
          "sum costs",cs,"deficits",ds,"four triangular row arrays",
          [x.hex() for x in pts],flush=True)
with (work/"results.pkl").open("wb") as f:
    pickle.dump((hit,example),f)
print("elapsed seconds",round(time.monotonic()-start,1),flush=True)
```
