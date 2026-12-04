```python
from collections import defaultdict, Counter
from itertools import product
from random import Random
from math import sqrt
from time import monotonic
from fractions import Fraction as F
import numpy as np

# Degree-preserving gluing: if the two child sign polynomials have the
# SAME quartic tensor on a shared core, their mux still has degree <=4.
# All variables outside that tensor can be placed in private banks.
# This is not the ordinary mux closure (which charged another degree).
R=Random(41407)
def truth(n,fn):
    return sum(int(fn(x))<<x for x in range(1<<n))
def grouped(t,x):
    return t>>(9*(x&7).bit_count()+3*((x>>3)&3).bit_count()+((x>>5)&3).bit_count())&1
def nine(x):
    p,t=x>>7&1,x>>8&1
    return p^grouped(0x9fc020100 if p==t else 0xfeed36805,(x&127)^(127*p))
def four(n,t):
    v=[1-2*(t>>x&1) for x in range(1<<n)]
    for i in range(n):
        for j in range(1<<n):
            if not j>>i&1:
                k=j^(1<<i)
                v[j],v[k]=v[j]+v[k],v[j]-v[k]
    if any(v[x] for x in range(1<<n) if x.bit_count()>4):return None
    assert all(8*y%(1<<n)==0 for y in v)
    return tuple((x,8*y//(1<<n)) for x,y in enumerate(v) if y)
def bits(m):
    while m:
        b=m&-m;m-=b
        yield b.bit_length()-1
def union(t):
    m=0
    for s,c in t:m|=s
    return m
def remap(t,perm,flip=0,neg=1):
    return tuple(sorted((sum(1<<perm[j] for j in bits(s)),
                         -neg*c if (s&flip).bit_count()%2 else neg*c) for s,c in t))
def canonical(t):
    # Collisions need to be sound, not complete: actual sorted quartic
    # tensors must coincide after relabeling, even when WL colors tie.
    top=[(s,c) for s,c in t if s.bit_count()==4]
    core=list(bits(union(top)))
    priv=list(bits(union(t)&~union(top)))
    if core:
        inc={i:[] for i in core}
        for s,c in top:
            v=tuple(bits(s))
            for i in v:inc[i].append((c,v))
        color={i:tuple(sorted(c for c,v in inc[i])) for i in core}
        lookup={v:k for k,v in enumerate(sorted(set(color.values())))}
        color={i:lookup[v] for i,v in color.items()}
        color={i:(color[i],tuple(sorted((c,tuple(sorted(color[k] for k in v)))
                                       for c,v in inc[i]))) for i in core}
        core.sort(key=color.get)
    order=core+priv
    if order!=list(range(len(order))):
        t=remap(t,{j:i for i,j in enumerate(order)})
    return tuple((s,c) for s,c in t if s.bit_count()==4),t
def glue(a,b,k,overlap=False):
    # Occasionally share some private inputs too. Never identify two
    # inputs from the same branch.
    n=union(a).bit_length(); m=union(b).bit_length()
    if overlap:
        v=list(range(k,n));R.shuffle(v)
        share=R.randint(0,min(n-k,m-k))
        vv=v[:share]+list(range(n,n+m-k-share))
        R.shuffle(vv)
        b=remap(b,dict(enumerate(list(range(k))+vv)))
        idx=n+m-k-share
    else:
        off=n-k;mask=(1<<k)-1
        b=tuple(((s&mask)|((s&~mask)<<off),c) for s,c in b)
        idx=n+m-k
    assert idx<=64
    a=dict(a);b=dict(b);v=[]
    for s in a.keys()|b.keys():
        x=a.get(s,0);y=b.get(s,0)
        assert not (x-y)%2
        if x+y:v.append((s,(x+y)//2))
        if x-y:
            assert s.bit_count()<4
            v.append((s|(1<<idx),(x-y)//2))
    return tuple(sorted(v))
def sub(n,t,i,b):
    low=(1<<i)-1
    return truth(n-1,lambda x:t>>((x&low)+2*(x&~low)+(b<<i))&1)

layers=[set() for _ in range(10)]
for n,t in [(9,truth(9,nine)),(7,truth(7,lambda x:grouped(0x9fc020100,x))),
            (7,truth(7,lambda x:grouped(0xfeed36805,x))),(6,0x7ff8eca8eac8e001),
            (5,0x7eeefac0),(3,0xe8)]:
    layers[n].add(t)
for n in range(9,0,-1):
    for t in layers[n]:
        for i,b in product(range(n),range(2)):
            layers[n-1].add(sub(n,t,i,b))
init=set()
for n,ts in enumerate(layers):
    for t in ts:
        a=four(n,t)
        if a is None:continue
        for f in (0,(1<<n)-1,R.randrange(1<<n),R.randrange(1<<n)):
            init.add(canonical(remap(a,list(range(n)),f,R.choice([-1,1])))[1])
for j in range(320):
    init.add(canonical(four(4,R.randrange(1<<16)))[1])
print("initial gates",len(init),flush=True)

def hull(points):
    best={}
    for x,y,t in points:
        if x not in best or y>best[x][0]:best[x]=y,t
    h=[]
    for x,(y,t) in sorted(best.items()):
        while len(h)>1:
            a,b,_=h[-2];c,e,_=h[-1]
            if (e-b)*(x-c)>(y-e)*(c-a):break
            h.pop()
        h.append((x,y,t))
    return h
def section(h,p):
    return next((y+(p-x)/(u-x)*(v-y),(v-y)/(u-x),t,s)
                for (x,y,t),(u,v,s) in zip(h,h[1:]) if x<=p<=u)
def scan(p,seconds):
    start=monotonic()
    z=1-2*p
    a,b=z.as_integer_ratio()
    U=b**4
    W=[a**i*b**(4-i) for i in range(5)]
    def evalpoly(t):
        grad=[0]*32;mu=0
        for s,c in t:
            d=s.bit_count()
            mu+=W[d]*c
            for i in bits(s):grad[i]+=W[d-1]*c
        # Both coordinates in units of 1/(16*U).
        return 8*U-mu,2*sum(map(abs,grad))
    def flip(t):
        n=union(t).bit_length()
        f=R.choice([R.getrandbits(n),1<<R.randrange(max(1,n)),(1<<n)-1,0])
        perm=list(range(n))
        if R.random()<.45:R.shuffle(perm)
        return remap(t,perm,f,R.choice([-1,1]))
    groups=defaultdict(list); seen=set();archive={}
    active=[];recent=[];elite=[]
    def add(t):
        top,t=canonical(t)
        if t in seen:return
        seen.add(t)
        entry=(t,top)
        if len(groups[top])<75:groups[top].append(t)
        elif R.random()<.1:groups[top][R.randrange(75)]=t
        if len(groups[top])==2:active.append(top)
        recent.append(entry)
        x,y=evalpoly(t)
        for q,sg in [(x,1),(16*U-x,-1)]:
            if q not in archive or y>archive[q][0]:
                archive[q]=(y,(t,top,sg))
    for t in init:add(t)
    count=0; peak=[]
    while monotonic()-start<seconds:
        if count%512==0:
            h=hull((x,y,t) for x,(y,t) in archive.items())
            gain,sl,lt,rt=section(h,p*16*U)
            elite=[(t,k) for x,y,(t,k,sg) in h]+[(lt[0],lt[1]),(rt[0],rt[1])]*6
            peak=[a for a in sorted(recent[-5000:],key=lambda e:
                  (lambda v:v[1]-float(sl)*min(v[0],16*U-v[0]))(evalpoly(e[0])),
                  reverse=True)[:80]]
            if gain**2>(2*16*U)**2:break
            if len(recent)>20000:del recent[:-8000]
        count+=1
        r=R.random()
        if r<.38:t,k=R.choice(elite)
        elif r<.52 and peak:t,k=R.choice(peak)
        elif r<.75:
            k=R.choice(active);t=R.choice(groups[k])
        else:t,k=R.choice(recent)
        if R.random()<.14:
            add(flip(t));continue
        n=union(k).bit_length()
        if R.random()<.53:
            s=R.choice(groups[k])
        else:
            s=t
            # Every quartic monomial is invariant under simultaneous core
            # reflection. Flips of private variables are unrestricted.
            nn=union(s).bit_length()
            f=(R.getrandbits(nn)&~((1<<n)-1))|R.choice([0,(1<<n)-1])
            s=tuple((u,-c if (u&f).bit_count()%2 else c) for u,c in s)
            if n>1 and R.random()<.5:
                perm=list(range(nn));i,j=R.sample(range(n),2);perm[i],perm[j]=j,i
                ss=remap(s,perm)
                if tuple((u,c) for u,c in ss if u.bit_count()==4)==k:s=ss
        if R.randrange(2):s,t=t,s
        g=glue(t,s,n,R.random()<.34)
        if R.random()<.21:g=flip(g)
        add(g)
    h=hull((x,y,t) for x,(y,t) in archive.items())
    gain,sl,l,r=section(h,p*16*U);gain/=16*U
    print("p",p,"trials",count,"gates",len(seen),"tensor classes",len(groups),
          "gain",gain,"ratio",float(gain)/2,"endpoint arities",
          union(l[0]).bit_length(),union(r[0]).bit_length(),flush=True)
    if gain>2:
        print("STRICT: scaled-8 sign Fourier sparse polynomials and output signs",l,r,flush=True)
        return True
    return False
for p in [F(3,8),F(1,4),F(5,16),F(3,16),F(7,16),F(1,2)]:
    if scan(p,39):break
```
