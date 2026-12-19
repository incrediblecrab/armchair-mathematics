```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import gcd, lcm
from random import Random
from time import monotonic
import numpy as np

# Refine ambient fusion using the entire pattern of commuting Fischer
# transpositions within each cycle, not just two character values.
# Also inventory the other orders: Fi23 has 98 ordinary classes (ATLAS),
# so distinct invariant values at other orders bound the number of
# mixed classes that could still be missing. Equality alone is not fusion.
start = monotonic()
sm = [[x ^ ((3 << i) if ((x >> i) ^ (x >> (i+1))) & 1 else 0)
       for x in range(4096)] for i in range(11)]
g1 = tuple(range(1,11))+(0,11)
g2 = list(range(12))
for c in ((2,6,10,7),(3,9,4,5)):
    for x,y in zip(c,c[1:]+c[:1]): g2[x]=y
pentads=set(combinations(range(11),5))
while pentads:
    b=min(pentads); orbit={b}; todo=[b]
    while todo:
        b=todo.pop()
        for g in (g1,g2):
            c=tuple(sorted(g[x] for x in b))
            if c not in orbit: orbit.add(c); todo.append(c)
    if len(orbit)==66: break
    pentads-=orbit
assert len(orbit)==66
half=[2048+sum(1<<x for x in b) for b in orbit]
witt=tuple(sorted(half+[4095^b for b in half]))
def coll(p,i): return tuple(sorted(sm[i][b] for b in p))
def oriented(p,i):
    a=[sm[i][b] for b in p[0]]
    return tuple(sorted(a)),p[1]^(sum(x>y for k,x in enumerate(a) for y in a[k+1:])%2)

pieces=[]; offset=0
for j,(base,move) in enumerate((
        (3,lambda b,i:sm[i][b]),((15,240,3840),coll),
        ((tuple(3<<(2*k) for k in range(6)),0),oriented),(witt,coll))):
    idx={base:0}; pts=[base]; rows=[]
    for p in pts:
        row=[]
        for i in range(11):
            q=move(p,i)
            if q not in idx: idx[q]=len(pts); pts.append(q)
            row.append(idx[q]+offset)
        rows.append(row)
    if j==0: internal=idx.copy()
    pieces.append(np.array(rows,np.int32).T)
    assert len(pts)==(66,5775,20790,5040)[j]
    offset+=len(pts)
S=np.concatenate(pieces,axis=1)
d=offset; ix=np.arange(d,dtype=np.int32)
def swap(i,j): return list(range(i,j))+list(reversed(range(i,j-1)))
def ev(w):
    g=ix
    for i in w: g=S[i,g]
    return g
hw=[[i] for i in (0,1,2,4,5,6,8,9,10)]
for i in (0,4): hw.append(sum((swap(i+k,i+4+k) for k in range(4)),[]))
H=np.array([ev(w) for w in hw])
reps=[0,5,66,67,71,87,112,120,334,479,968,5841,5843,5856,6010,6023,
      6382,6798,10411,26631,26676,26680]
qs=[0,84,66,12,71,87,566,365,334,6580,6010,5841,2120,6967,968,6023,
    6382,8716,27700,16750,26676,31460]
t=np.full(d,-1,np.int32); t[reps]=qs
cur=np.array(reps,np.int32)
while len(cur):
    ends=H[:,cur].ravel(); edges=np.flatnonzero(t[ends]<0)
    nxt,fi=np.unique(ends[edges],return_index=True); pick=edges[fi]
    t[nxt]=H[pick//len(cur),t[cur[pick%len(cur)]]]; cur=nxt
assert np.array_equal(t[t],ix) and all(np.array_equal(t[g],g[t]) for g in H)
gens=np.vstack((S,t))
anchors=[internal[3<<i] for i in range(11)]+[66]

adj=np.empty((d,(d+7)//8),np.uint8)
root=S[0]==ix; root[0]=False
adj[0]=np.packbits(root,bitorder="little")
seen=np.zeros(d,bool); seen[0]=True; cur=np.array([0],np.int32)
while len(cur):
    ends=gens[:,cur].ravel(); edges=np.flatnonzero(~seen[ends])
    nxt,fi=np.unique(ends[edges],return_index=True); pick=edges[fi]
    if not len(nxt): break
    prev=cur[pick%len(cur)]; steps=pick//len(cur)
    for k,g in enumerate(gens):
        ids=np.flatnonzero(steps==k)
        for z in np.array_split(ids,max(1,(len(ids)+31)//32)):
            if len(z):
                rows=np.unpackbits(adj[prev[z]],axis=1,count=d,bitorder="little")
                adj[nxt[z]]=np.packbits(rows[:,g],axis=1,bitorder="little")
    seen[nxt]=True; cur=nxt
assert seen.all()
def order(g):
    n=1
    for x in anchors:
        y=int(g[x]); k=1
        while y!=x: y=int(g[y]); k+=1
        n=lcm(n,k)
    return n
def inverse(g):
    p=np.empty_like(g); p[g]=ix
    return p
def power(g,n):
    r=ix
    while n:
        if n&1: r=g[r]
        n//=2
        if n: g=g[g]
    return r
@cache
def divs(n): return tuple(b for b in range(1,n+1) if n%b==0)
def mixed(n):
    if n%6: return False
    for p in (2,3):
        while n%p==0: n//=p
    return n==1
def parts(n,cap=12):
    if n==0: yield ()
    for k in range(min(n,cap),0,-1):
        for mu in parts(n-k,k): yield (k,)+mu

# A profile entry (l,m,v) counts VERTICES in l-cycles with internal
# adjacency offsets recorded by mask m. Undirectedness means offsets
# 1,...,floor(l/2) suffice. This profile transforms exactly under powers.
def profile(g,n):
    assert n<=112
    ll=np.full(d,n,np.int32)
    for b in reversed(divs(n)[:-1]): ll[power(g,b)==ix]=b
    mask=np.zeros(d,np.uint64); v=ix
    for j in range(1,n//2+1):
        v=g[v]
        bit=(((adj[ix,v>>3]>>(v&7))&1) & (ll>=2*j)).astype(np.uint64)
        mask |= bit << np.uint64(j-1)
    enc=(mask<<np.uint64(7)) | ll.astype(np.uint64)
    keys,counts=np.unique(enc,return_counts=True)
    ans=tuple(sorted((int(k)&127,int(k)>>7,int(c)) for k,c in zip(keys,counts)))
    assert all(v%l==0 for l,m,v in ans) and lcm(*(l for l,m,v in ans))==n
    return ans
@cache
def decimate(l,m,k):
    ll=l//gcd(l,k)
    out=0
    for j in range(1,ll//2+1):
        b=(j*k)%l; b=min(b,l-b)
        out|=((m>>(b-1))&1)<<(j-1)
    return ll,out
@cache
def descendants(P):
    n=lcm(*(l for l,m,v in P))
    result={}
    for k in range(1,n+1):
        cnt=Counter()
        for l,m,v in P: cnt[decimate(l,m,k%l)]+=v
        Q=tuple((a,b,c) for (a,b),c in sorted(cnt.items()))
        result.setdefault((n//gcd(n,k),Q),k)
    return result

sources=defaultdict(dict); visits=Counter(); certified={}
def record(g,src,inverter=None):
    n=order(g)
    bucket=(src[0],n,tuple(int(np.count_nonzero(power(g,b)==ix))
                             for b in divs(n)[:-1]))
    visits[bucket]+=1
    if src[0]!="S" and visits[bucket]>12: return
    P=profile(g,n)
    for key,k in descendants(P).items():
        sources[key].setdefault(src[0],(src,k))
        if inverter is None or not mixed(key[0]) or key in certified: continue
        s=power(g,k); c=inverse(s); h=s[s]
        assert np.array_equal(inverter[s[inverter]],c)
        assert np.array_equal(c[h],s) and not np.array_equal(h,ix)
        assert sum(any(np.array_equal(x[h],y) for y in (s,c)) for x in (s,c))==1
        certified[key]=(src,k)

for mu in parts(12):
    w=[]; iw=[]; i=0
    for m in mu:
        w.extend(range(i,i+m-1))
        for j in range(m//2): iw.extend(swap(i+j,i+m-1-j))
        i+=m
    record(ev(w),("S",mu),ev(iw))

invs=[ev(range(0,2*j,2)) for j in range(1,7)]
rng=Random(230010); pool=list(gens)+[inverse(x) for x in gens]
def update():
    i=rng.randrange(len(pool)); j=rng.randrange(len(pool)-1)
    if j>=i: j+=1
    p=pool[i]; q=pool[j]
    if rng.getrandbits(1): q=inverse(q)
    pool[i]=p[q] if rng.getrandbits(1) else q[p]
    return pool[i]
for _ in range(600): update()
for trial in range(10000):
    if monotonic()-start>215: break
    update(); g=update(); i=rng.randrange(6); j=rng.randrange(6)
    a=invs[i]; b=g[invs[j][inverse(g)]]
    record(a[b],("D",trial,i+1,j+1),a)
    record(g,("G",trial))

print("Trials completed:",trial+1,"distinct exact ambient profiles:",len(sources),
      "class-number slack:",98-len(sources),flush=True)
assert len(sources)<=98
print("Order: distinct profiles; profiles with explicit inversion certificate if mixed")
for n in sorted({n for n,P in sources}):
    print(n,sum(m==n for m,P in sources),
          sum(m==n for m,P in certified) if mixed(n) else "-")

# Print a compact, collision-free identifier WITHIN THIS RUN by sorting
# exact profiles within each order. Keep cycle structure in the identifier
# for ease of comparison to the preceding ledgers.
for n in sorted({n for n,P in sources if mixed(n)}):
    for j,(nn,P) in enumerate(sorted(k for k in sources if k[0]==n),1):
        cycles=Counter()
        for l,m,v in P: cycles[l]+=v//l
        src=sources[(nn,P)]
        print("mixed",n,j,"cycles",tuple(sorted(cycles.items())),
              "distinct cycle colors",len(P),"witness",certified.get((nn,P)),
              "generic only" if (nn,P) not in certified else "",
              src.get("G") if (nn,P) not in certified else "")

# Compute the actual S12 image constraints for every mixed source, rather
# than inferring labels from populations. A common index is not a fusion proof.
for n in (6,12,18,24):
    cl=sorted(k for k in sources if k[0]==n)
    buckets=defaultdict(list)
    for mu in parts(12):
        if lcm(*mu)!=n: continue
        w=[]; i=0
        for m in mu: w.extend(range(i,i+m-1)); i+=m
        buckets[1+cl.index((n,profile(ev(w),n)))].append(".".join(map(str,mu)))
    print("S12 -> profile buckets",n,sorted(buckets.items()))
```
