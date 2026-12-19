```python
from itertools import combinations as C, product
from collections import Counter, defaultdict
from functools import reduce
from math import gcd, comb, prod
import numpy as np

# All twelve-plane F4 subsets, keeping every possible distinguished singleton.
def canonical(v):
    d=reduce(gcd,v,0)
    if next(x for x in v if x)<0: d=-d
    return tuple(x//d for x in v)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def mask(ids): return sum(1<<i for i in ids)
def indices(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
A=set()
for i in range(4):
    a=[0]*4; a[i]=1; A.add(tuple(a))
    for j in range(i+1,4):
        for s in (-1,1):
            v=a.copy(); v[j]=s; A.add(tuple(v))
A.update((1,)+w for w in product((-1,1),repeat=3))
A=sorted(A); assert len(A)==24
def det3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))
def perp(a,b,c):
    return tuple((-1)**i*det3(a[:i]+a[i+1:],b[:i]+b[i+1:],c[:i]+c[i+1:]) for i in range(4))
planes=set()
for a,b,c in C(A,3):
    v=perp(a,b,c)
    if any(v): planes.add(mask(i for i,d in enumerate(A) if dot(v,d)==0))
lines=set()
for i,j in C(range(24),2):
    u=1<<i|1<<j
    lines.add(reduce(int.__and__,(p for p in planes if p&u==u)))
assert max(p.bit_count() for p in planes)<12

def table(bits):
    t=[0]*(1<<len(bits))
    for m in range(1,len(t)):
        b=m&-m; t[m]=t[m-b]|bits[b.bit_length()-1]
    return t
gens=[]
for g in ((0,1,-1,0),(0,0,1,-1),(0,0,0,1),(1,-1,-1,-1)):
    dst=[]; flip=0
    for v in A:
        w=tuple(dot(g,g)*x-2*dot(g,v)*y for x,y in zip(v,g))
        d=1<<A.index(canonical(w)); dst.append(d)
        if next(x for x in w if x)<0: flip|=d
    gens.append((table(dst[:12]),table(dst[12:]),flip))
start=mask(i for i,a in enumerate(A) if dot(a,(16,8,4,1))<0)
topes={start}; queue=[start]
for x in queue:
    for lo,hi,f in gens:
        y=(lo[x&4095]|hi[x>>12])^f
        if y not in topes: topes.add(y); queue.append(y)
assert len(topes)==1152
print("F4 sorted normals:",A,flush=True)

shapes=defaultdict(list)
for a,b,c in product(range(1,10),repeat=3):
    if a<=b<=c and a+b+c==11:
        s=(1,a,b,c)
        shapes[sum(comb(d,2) for d in s),prod(d+1 for d in s)].append(s)
def nice_parts(E,ids,L,T):
    lam=sum(comb(f.bit_count()-1,2) for f in L)
    ss=shapes.get((lam,len(T)),())
    if not ss: return
    P={f&E for f in planes if (f&E).bit_count()>=3}
    for shape in ss:
        choices={}
        for d in set(shape):
            choices[d]=[]
            for tup in C(ids,d):
                m=mask(tup)
                if all((t:=(m&f).bit_count())<=1 or t==f.bit_count()-1 for f in L):
                    choices[d].append(m)
        def walk(blocks,unused):
            i=len(blocks); d=shape[i]
            candidates=choices[d] if i<3 else (unused,)
            for b in candidates:
                if b&unused!=b or (i and d==shape[i-1] and b<=blocks[-1]): continue
                q=blocks+(b,)
                if i<3:
                    yield from walk(q,unused^b)
                elif all(sum(bool(f&m) for m in q)==2 and any((f&m).bit_count()==1 for m in q) for f in L) and all(sum(bool(f&m) for m in q)<=3 and any((f&m).bit_count()==1 for m in q) for f in P):
                    yield q
        yield from walk((),E)
def polynomial(ds):
    c=[1]
    for d in ds:
        z=[0]*(len(c)+d)
        for i,k in enumerate(c):
            for j in range(d+1): z[i+j]+=k
        c=z
    return tuple(c)
def lattice(T,b):
    M=T^b
    present=np.zeros(4096,dtype=bool); present[M]=True
    cl=np.full(4096,4095,dtype=np.uint16); cl[M]=M
    for j in range(12):
        v=cl.reshape(-1,2,1<<j); v[:,0,:]&=v[:,1,:]
    return bool(present[cl[np.bitwise_or.outer(M,M)]].all())

visited=bytearray(1<<24)
profile=Counter(); counts=Counter(); shapes_seen=Counter()
survivors=[]; examples={}; sample_survivor=None
E=(1<<12)-1
while E<1<<24:
    if not visited[E]:
        visited[E]=1; orbit=[E]
        for x in orbit:
            low=x&4095; high=x>>12
            for lo,hi,_ in gens:
                y=lo[low]|hi[high]
                if not visited[y]: visited[y]=1; orbit.append(y)
        wt=len(orbit); counts["orbits"]+=1; counts["subsets"]+=wt
        ids=tuple(indices(E)); L={f&E for f in lines if (f&E).bit_count()>=2}
        T={t&E for t in topes}
        parts=list(nice_parts(E,ids,L,T))
        if parts:
            counts["nice orbits"]+=1; counts["nice subsets"]+=wt
            counts["nice partitions"]+=len(parts)*wt
            TT=np.array(sorted(mask(j for j,i in enumerate(ids) if t>>i&1) for t in T),dtype=np.uint16)
            by_h=defaultdict(list)
            for q in parts:
                for h in q:
                    if h.bit_count()==1: by_h[h].append(q)
            cache={}
            for hb,qs in by_h.items():
                shape=tuple(sorted(x.bit_count() for x in qs[0] if x!=hb))
                assert all(tuple(sorted(x.bit_count() for x in q if x!=hb))==shape for q in qs)
                Q=polynomial(shape); h=ids.index(hb.bit_length()-1)
                side=[int(t) for t in TT if not (int(t)>>h&1)]
                one=[]; common=[]
                for b in side:
                    hist=[0]*12
                    for t in side: hist[(t^b).bit_count()]+=1
                    if tuple(hist)!=Q: continue
                    one.append(b); k=min(b,4095^b)
                    if k not in cache: cache[k]=lattice(TT,k)
                    if cache[k]: common.append(b)
                counts["distinguished pairs"]+=wt
                shapes_seen[shape]+=wt
                profile[shape,len(one),len(common)]+=wt
                if not common:
                    lb=[]
                    for b in side:
                        k=min(b,4095^b)
                        if k not in cache: cache[k]=lattice(TT,k)
                        if cache[k]: lb.append(b)
                    survivors.append((ids,h,shape,tuple(one),tuple(lb),wt))
                    if sample_survivor is None: sample_survivor=(qs[0],side,TT.tolist())
                elif shape not in examples:
                    examples[shape]=(ids,ids[h],tuple(tuple(indices(f)) for f in qs[0]),Q,len(T),one,common)
    u=E&-E; v=E+u; E=v|(((v^E)//u)>>2)
assert counts["subsets"]==comb(24,12)
print("totals",dict(counts))
print("pairs by non-singleton-block shape",sorted(shapes_seen.items()))
print("(shape, one-sided matches, matches passing joins) -> weighted pairs",sorted(profile.items()))
print("examples (global IDs, global h, global parts, Q, chamber count, matched local masks, joint local masks)",examples)
print("surviving orbit-representative/singletons",len(survivors))
for row in survivors[:15]: print("survivor",row)
```
