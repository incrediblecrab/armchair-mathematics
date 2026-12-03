```python
from math import comb
from functools import lru_cache
from random import Random
from time import monotonic
from hashlib import sha256
from struct import pack as binary
import base64, zlib
import numpy as np

# Standalone: no files or interpreter state from earlier turns are needed.
start = monotonic()
p = q = 2
d = 15
J = range(16)
pop = np.array([s.bit_count() for s in range(1 << d)], dtype=np.int8)
pm = [(1 << j) - 1 for j in J]

def L(m, r):
    return sum(comb(m, i) for i in range(r + 1))

splits = [2*L(p+2*r,r)*L(q+14-2*r,7-r) for r in range(8)]
B = max(splits)

def mask(arr):
    return int.from_bytes(np.packbits(arr, bitorder="little").tobytes(), "little")

def bits(m):
    while m:
        v = m & -m
        yield v.bit_length()-1
        m ^= v

def first(m):
    return (m & -m).bit_length()-1

def planted(u, r):
    a,s,b = u
    return (s & pm[2*r]).bit_count() >= a+r and (s >> (2*r+1)).bit_count()+b <= 7-r

V = []
for s in range(1 << d):
    k = s.bit_count()
    h = max(2*(s & pm[j]).bit_count()-j for j in J)
    for a in range(min(p,h//2)+1):
        for b in range(min(q,(h+d-2*k)//2)+1):
            V.append((a,s,b))
assert all(a+b < 7 for a,s,b in V)

class Graph:
    def __init__(self,U):
        a,s,b = np.array(U,dtype=np.int32).T
        k = pop[s]
        f,g = [],[]
        for j in J:
            c = pop[s & pm[j]]
            f.append([mask(c-a >= h) for h in range(23)])
            g.append([mask(d-j-k+c-b >= h) for h in range(23)])
        self.data = []
        for a,s,b in U:
            k = s.bit_count()
            peaks = [0]+[j for j in range(1,d) if ((s>>(j-1))&3)==1]+[d]
            jc = [(j,(s & pm[j]).bit_count()) for j in peaks]
            self.data.append(([f[j][j-c+a] for j,c in jc],
                              [g[j][k-c+b] for j,c in jc]))
    def row(self,i):
        x=y=0
        us,vs=self.data[i]
        for z in us: x |= z
        for z in vs: y |= z
        return x & y

# Merge only exactly equal closed neighborhoods (including self-pairs).
raw=Graph(V)
bucket={}
ids=[]
R=[]
W=[]
rep=[]
for i,u in enumerate(V):
    n=raw.row(i)
    assert (n>>i)&1
    key=hash(n)
    for g in bucket.get(key,()):
        if raw.row(rep[g])==n:
            break
    else:
        g=len(R)
        bucket.setdefault(key,[]).append(g)
        R.append(u)
        W.append(0)
        rep.append(i)
    W[g]+=comb(p,u[0])*comb(q,u[2])
    ids.append(g)
del raw,bucket
N=len(R)
full=(1<<N)-1
G=Graph(R)
row=lru_cache(maxsize=384)(G.row)
planes=[mask([(w>>j)&1 for w in W]) for j in range(max(W).bit_length())]

def weight(m):
    return sum((m & plane).bit_count()<<j for j,plane in enumerate(planes))

seeds=[]
for r in range(8):
    included=bytearray(N)
    for i,u in enumerate(V):
        if planted(u,r): included[ids[i]]=1
    A=mask(np.frombuffer(included,dtype=np.uint8))
    assert weight(A)>=splits[r]
    seeds.append(A)
print("TARGET",B+1,"splits",splits,"types",len(V),"quotient",N,
      "seed weights",list(map(weight,seeds)),flush=True)

def hit(Q):
    selected=bytearray(N)
    for i in bits(Q): selected[i]=1
    boolean=np.fromiter((selected[g] for g in ids),dtype=np.uint8,count=len(V))
    M=mask(boolean)
    # Check every raw selected row against *all* selected columns, not just reps.
    # This independent implementation uses every prefix, not just its peaks.
    a,s,b=np.asarray(V,dtype=np.int32).T
    k=pop[s]
    f=[]; g=[]
    for j in J:
        c=pop[s & pm[j]]
        f.append([mask(c-a>=h) for h in range(23)])
        g.append([mask(c-k-b >= h-d+j) for h in range(23)])
    val=0
    for i in np.flatnonzero(boolean):
        aa,ss,bb=V[i]
        kk=ss.bit_count()
        x=y=0
        for j in J:
            c=(ss & pm[j]).bit_count()
            x |= f[j][j-c+aa]
            y |= g[j][kk-c+bb]
        assert M & ~(x&y)==0
        val+=comb(p,aa)*comb(q,bb)
    assert val==weight(Q)>B
    enc=base64.b85encode(zlib.compress(M.to_bytes((len(V)+7)//8,"little"),9)).decode()
    print("HIT: (n,p,q)",(19,p,q),"weight",val,"splits",splits,
          "type membership bitmap, V in generation order, little-endian/zlib/base85:",enc,flush=True)
    raise SystemExit

for A in seeds:
    if weight(A)>B: hit(A)

a,s,b=np.asarray(R,dtype=np.int32).T
k=pop[s]
dm=[]
for j in J:
    c=pop[s & pm[j]]
    x,y=c-a,c-k-b
    dm.append(({h:mask(x<=h) for h in range(int(x.min()),int(x.max())+1)},
               {h:mask(y<=h) for h in range(int(y.min()),int(y.max())+1)}))

def dominated(i):
    # Every closed neighborhood represented here is contained in row(i):
    # neither its prefix-sum intersection score nor its union score
    # exceeds that of i at any prefix.
    a,s,b=R[i]
    k=s.bit_count()
    m=full
    for j,(f,g) in enumerate(dm):
        c=(s & pm[j]).bit_count()
        m &= f[c-a] & g[c-k-b]
    return m

def anchors(D):
    return sorted(((weight(D&A),r,D&A) for r,A in enumerate(seeds)),key=lambda t:(-t[0],t[1]))

def pivot(D,tag):
    ar=anchors(D)
    A=ar[0][2]
    C=next((x for _,_,x in ar[1:] if x!=A),0)
    rng=Random("trace15/"+tag)
    best=(-1,-1,-1,-1)
    for src,other in ((A,C),(C,A)):
        ix=list(bits(src & ~other))
        if len(ix)>900: ix=rng.sample(ix,900)
        for i in ix:
            m=dominated(i)
            n=row(i)
            v,h=weight(m&src),weight(other & ~n)
            best=max(best,(min(v,h),v*h,min((m&D).bit_count(),(D & ~n).bit_count()),i))
    if best[0]<=0:
        ix=list(bits(D))
        if len(ix)>900: ix=rng.sample(ix,900)
        for i in ix:
            v,h=weight(dominated(i)&D),weight(D & ~row(i))
            best=max(best,(min(v,h),v*h,0,i))
    return best[-1]

def compatible(u,v):
    a,s,b=u
    c,t,e=v
    need=max(a+c,s.bit_count()+t.bit_count()+b+e-d)
    return any((s & m).bit_count()+(t & m).bit_count()-j>=need for j,m in enumerate(pm))

def cover(D,tag,mode=0):
    ar=anchors(D)
    lower,r,A=ar[0]
    rival=next((m for _,_,m in ar[1:] if m!=A),0)
    ax=set(bits(A)); bx=set(bits(rival))
    free=[]
    order=[]
    outside=D & ~A
    for i in bits(D):
        ina=i in ax
        h=(outside if ina else A) & ~row(i)
        if not ina:
            if not h: free.append(i)
            if h.bit_count()<W[i]+lower-B and lower+W[i]-weight(h)>B:
                hit((A & ~h)|(1<<i))
        order.append((ina, h.bit_count() if not mode else weight(h),
                      i not in bx, -W[i], R[i], i))
    if free:
        # Keep the entire planted intersection, then fill with compatible outsiders.
        F=mask([False]*N) if not free else sum(1<<i for i in free)
        H=A
        for i in sorted(free,key=lambda i:(-W[i],i)):
            if (F>>i)&1:
                H |= 1<<i
                F &= row(i)
        lower=max(lower,weight(H))
        if lower>B: hit(H)
    order.sort()
    ix=[z[-1] for z in order]
    U=[R[i] for i in ix]
    H=Graph(U)
    adj=lru_cache(maxsize=256)(H.row)
    remaining=[W[i] for i in ix]
    anchor=mask([i in ax for i in ix])
    active=(1<<len(ix))-1
    digest=sha256()
    upper=classes=pairs=0
    while active:
        i=first(active)
        C=[i]
        avail=active & ~adj(i)
        x=avail & anchor
        if x:
            j=first(x); C.append(j); avail &= ~adj(j)
        while avail:
            j=first(avail); C.append(j); avail &= ~adj(j)
        w=min(remaining[i] for i in C)
        for t,i in enumerate(C):
            for j in C[:t]:
                assert not compatible(U[i],U[j])
            remaining[i]-=w
            if remaining[i]==0: active ^= 1<<i
        upper+=w; classes+=1; pairs+=len(C)*(len(C)-1)//2
        digest.update(binary("<"+"I"*(len(C)+2),w,len(C),*(ix[i] for i in C)))
    assert not any(remaining) and upper>=lower
    adj.cache_clear()
    print("COVER",tag,"mode",mode,"vertices",len(ix),"anchor",r,"interval",(lower,upper),
          "excess",upper-B,"classes",classes,"checked_pairs",pairs,"sha256",digest.hexdigest(),
          "elapsed",round(monotonic()-start,1),flush=True)
    return upper

# Fork is exhaustive even without assuming that the clique itself is maximal:
# either it lies in row(i), or it has a member incompatible with i and hence
# cannot contain any vertex dominated by i. No lower-layer caps are used.
todo=[("R",full)]
done=[]
while todo and monotonic()-start<252:
    tag,D=todo.pop()
    if tag!="R":
        ub=cover(D,tag)
        if ub<=B:
            done.append(tag)
            continue
    i=pivot(D,tag)
    plus=D & row(i)
    minus=D & ~dominated(i)
    assert plus!=D and minus!=D
    print("FORK",tag,"rep",i,"type",R[i],"child sizes",plus.bit_count(),minus.bit_count(),
          "child seed weights",anchors(plus)[0][0],anchors(minus)[0][0],flush=True)
    todo.extend([(tag+"-",minus),(tag+"+",plus)])
print("CERTIFIED_LEAVES",done,"UNRESOLVED",[tag for tag,D in todo],
      "TARGET",B+1,"elapsed",round(monotonic()-start,1))
```
