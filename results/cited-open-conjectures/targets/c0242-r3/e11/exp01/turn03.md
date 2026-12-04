```python
from math import comb, isqrt, prod
from collections import defaultdict
from itertools import groupby
from time import monotonic
import numpy as np

n,d = 8279,8276
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def interval(a,b):
    return ((1<<(b-a+1))-1)<<a

def runs(xs):
    return [(g[0],g[-1]) for _,it in groupby(enumerate(xs),lambda z:z[1]-z[0])
            if (g:=[x for _,x in it])]

U=sum(interval(a,b) for a,b in [(287,2068),(2073,4000),(4279,6206),(6211,7992)])
parent=list(range(n+2))
zero=n+1
for k in range(n+1):
    if not (U>>k)&1:
        parent[k]=zero

def root(k):
    while parent[k]!=k:
        parent[k]=parent[parent[k]]
        k=parent[k]
    return k

def link(x,y):
    x,y=root(x),root(y)
    if x==y:
        return False
    if y==zero or (x!=zero and x>y):
        x,y=y,x
    parent[y]=x
    return True

c=[1]
for j in range(d):
    c.append(-c[-1]*(d-j)//(j+1))

# Lucas support, including primes <= sqrt(d) omitted in the first two runs.
bands={}
for p in range(2,d+1):
    if any(p%v==0 for v in range(2,isqrt(p)+1)):
        continue
    h=1
    v=1
    z=d
    while z:
        a=z%p
        if h==1:
            v=(1<<(a+1))-1
        else:
            v=sum(v<<(h*i) for i in range(a+1))
        z//=p
        h*=p
    bands[p]=(v|(v<<1)|(v<<2)|(v<<3))&U

CAP=1<<22
def prepare(p,positions,reps):
    cols={}
    for k,i in zip(positions,reps):
        if i==zero:
            continue
        v=cols.setdefault(i,[0]*4)
        for t in range(4):
            if 0<=k-t<=d:
                v[t]+=c[k-t]%p
    grouped=defaultdict(list)
    for i,vs in cols.items():
        v=[x%p for x in vs]
        a=next((x for x in v if x),0)
        if a:
            inv=pow(a,-1,p)
            grouped[tuple(x*inv%p for x in v)].append((i,a))
    domains=[]
    work=1
    for v,it in grouped.items():
        if len(it)>14:
            return
        vals=[0]
        for _,w in it:
            vals += [(z+w)%p for z in vals]
        dom=tuple(dict.fromkeys(vals))
        domains.append((v,it,vals,dom))
        work*=len(dom)
        if work>CAP*CAP:
            return
    sides=[[],[]]
    sizes=[1,1]
    for g in sorted(domains,key=lambda g:-len(g[3])):
        j=int(sizes[1]<sizes[0])
        sides[j].append(g)
        sizes[j]*=len(g[3])
    if max(sizes)<=CAP:
        return sum(sizes),sides

rep=sum(1<<(15*t) for t in range(4))
high=(1<<14)*rep
def keys(gs,p,sign):
    a=np.empty(prod(len(g[3]) for g in gs),dtype=np.int64)
    h=1
    a[0]=0
    for v,_,_,dom in gs:
        for i,z in enumerate(dom[1:],1):
            b=sum((sign*z*x%p)<<(15*t) for t,x in enumerate(v))
            x=a[:h]+b
            a[i*h:(i+1)*h]=x-p*(((x+((1<<14)-p)*rep)&high)>>14)
        h*=len(dom)
    return a

def solve(p,sides):
    l,r=sides
    L,R=keys(l,p,1),keys(r,p,-1)
    order=np.argsort(L)
    A=L[order]
    hits=[]
    count=0
    for a in range(0,len(R),1<<17):
        x=R[a:a+(1<<17)]
        lo=A.searchsorted(x,'left')
        hi=A.searchsorted(x,'right')
        js=np.flatnonzero(hi>lo)
        count+=int(np.sum(hi-lo))
        if count<=1024:
            for j in js:
                hits.extend((int(i),int(j)+a) for i in order[lo[j]:hi[j]])
    assert count>0
    if count>1024:
        return count,[],[]
    # A packed signature describes a variable on all matching aggregate tuples.
    # An ambiguous bit within a group cannot equal a bit in another group:
    # realizations of different groups at a fixed tuple are independent.
    fixedsig=defaultdict(list)
    local=[]
    for side,gs in enumerate(sides):
        idx=[h[side] for h in hits]
        for _,items,vals,dom in gs:
            zs=[dom[i%len(dom)] for i in idx]
            idx=[i//len(dom) for i in idx]
            allowed=set(zs)
            masks=[m for m,z in enumerate(vals) if z in allowed]
            localgroups=defaultdict(list)
            for b,(i,_) in enumerate(items):
                signature=sum(1<<j for j,m in enumerate(masks) if (m>>b)&1)
                localgroups[signature].append(i)
                byzero={vals[m] for m in masks if not (m>>b)&1}
                byone={vals[m] for m in masks if (m>>b)&1}
                if byzero.isdisjoint(byone):
                    sig=sum(1<<j for j,z in enumerate(zs) if z in byone)
                    fixedsig[sig].append(i)
            local.extend(localgroups.values())
    forced=fixedsig.pop(0,[])
    equal=[]
    for g in list(fixedsig.values())+local:
        equal.extend((g[0],i) for i in g[1:])
    return count,forced,equal

pos={p:tuple(bits(b)) for p,b in bands.items() if 0<b.bit_count()<=190}
cache={}
seen={}
record=[]
diagnostics=[]
start=monotonic()
while monotonic()-start<225:
    choices=[]
    for p,ks in pos.items():
        rr=tuple(root(k) for k in ks)
        if seen.get(p)==rr or all(i==zero for i in rr):
            continue
        if p not in cache or cache[p][0]!=rr:
            cache[p]=rr,prepare(p,ks,rr)
        plan=cache[p][1]
        if plan:
            choices.append((plan[0],-p))
    if not choices:
        break
    _,pp=min(choices)
    p=-pp
    rr,(_,sides)=cache[p]
    seen[p]=rr
    count,forced,equal=solve(p,sides)
    z=[i for i in forced if link(i,zero)]
    e=[(i,j) for i,j in equal if link(i,j)]
    diagnostics.append((p,len(set(rr)-{zero}),count,len(z),len(e)))
    if z or e:
        record.append((p,len(set(rr)-{zero}),count,len(z),len(e)))
    if len(record)<=10 and (z or e):
        print("join",record[-1],"new zeros",z[:22],"new equalities",e[:24],flush=True)

classes=defaultdict(list)
for k in range(n+1):
    classes[root(k)].append(k)
remaining=[k for k in range(n+1) if root(k)!=zero]
print("productive (prime, input classes, aggregate solutions, zero merges, equality merges)",record)
print("other joins", [x[:3] for x in diagnostics if x[3:]==(0,0)])
print("remaining",len(remaining),"bits,",len(classes)-1,"independent classes; ranges",runs(remaining))
print("nontrivial class sample", [g[:24] for i,g in classes.items() if i!=zero and len(g)>1][:15])
print("seconds",round(monotonic()-start,2))
```
