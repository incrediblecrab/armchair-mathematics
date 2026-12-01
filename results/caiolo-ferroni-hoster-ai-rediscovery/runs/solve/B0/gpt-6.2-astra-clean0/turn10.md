```python
import numpy as np, time
from functools import lru_cache
from collections import Counter
T=time.monotonic()
def lin(cols,x):
    a=0
    while x:
        b=x&-x;a^=cols[b.bit_length()-1];x-=b
    return a
def span(cols):
    A=[0]
    for v in cols:A += [w^v for w in A]
    return A
def bases4():
    for a in range(1,16):
        for b in range(1,16):
            if b in (a,b^a) or b==a:continue
            sp={0,a,b,a^b}
            for c in range(1,16):
                if c in sp:continue
                s=sp|{u^c for u in sp}
                for d in range(1,16):
                    if d not in s:yield (a,b,c,d)
L=[tuple(span(cols)) for cols in bases4()]
assert len(L)==20160
def action(p):
    z=np.zeros(1<<len(p),np.int32)
    for i,j in enumerate(p):
        a=1<<i
        z[a:2*a]=z[:a]|(1<<j)
    return z
def orbit_partition(n,gens):
    idx=np.arange(1<<n,dtype=np.int32); v=idx.copy()
    acts=[action(g) for g in gens]
    while True:
        old=v
        for a in acts:v=np.minimum(v,v[a])
        if np.array_equal(old,v):break
    return [int(i) for i in np.flatnonzero(idx==v)]
perms=[[u-1 for u in p[1:]] for p in L]
simple=[tuple(lin(tuple((1<<j)^(1<<((j+1)%4)) if j==i else 1<<j for j in range(4)),x) for x in range(16)) for i in range(4)]
A=orbit_partition(15,[[v-1 for v in p[1:]] for p in simple])
print("hyperplane types",len(A),flush=True)
def compose(p,q):return tuple(p[i] for i in q)
def generators(elts):
    id=tuple(range(16));ss={id};gs=[]
    for p in elts:
        if p in ss:continue
        gs.append(p); queue=list(ss)
        while queue:
            t=queue.pop()
            for g in gs:
                u=compose(t,g)
                if u not in ss:ss.add(u);queue.append(u)
        if len(ss)==len(elts):break
    assert len(ss)==len(elts)
    return gs
S=[1]
for v in range(1,32):
    b=1<<v
    for s in S.copy():
        if s&b:continue
        t=s
        for j in range(32):
            if (s>>j)&1:t|=1<<(j^v)
        S.append(t)
    S=list(set(S))
S.sort(key=int.bit_count);D=[s.bit_count().bit_length()-1 for s in S]
assert len(S)==374
# Reduce the exact convolution recurrence to a few small dense integer matrix
# products on a batch of matroids. Every subspace U defines a flat iff its
# chosen points are not all in one hyperplane of U.
by=[[s for s,d in zip(S,D) if d==j] for j in range(6)]
spaces=[np.array(s,dtype=np.int64) for s in by]
maps={(u,d):np.array([[int(a&b==a) for b in by[d]] for a in by[u]],dtype=np.int64) for u in range(6) for d in range(u+1,6)}
# integer bounds: coordinates involve at most flags of PG(4,2), fit int64.
def solve(masks):
    masks=np.array(masks,dtype=np.int64)
    active=[]
    for d,arr in enumerate(spaces):
        if not d:active.append(np.ones((len(masks),1),np.int64));continue
        good=np.ones((len(masks),len(arr)),bool)
        for k,b in enumerate(by[d]):
            dif=[b^a for a in by[d-1] if b&a==a]
            good[:,k]=((masks[:,None]&np.array(dif))!=0).all(axis=1)
        active.append(good.astype(np.int64))
    fs=[active[0][:,:,None]]
    for d in range(1,6):
        w=np.zeros((len(masks),len(by[d]),d+1),np.int64)
        if d==5:h=w.copy()
        for u in range(d):
            k=d-u;sign=(-1)**(k+1)
            p=(fs[u].transpose(0,2,1)@maps[u,d]).transpose(0,2,1)
            for i in range(k+1):w[:,:,i:i+u+1]+=sign*p
            if d==5:h[:,:,k:k+u+1]-=sign*p
        fs.append(w*active[d][:,:,None])
    h=(h+w)[:,0][active[5][:,0]!=0]
    assert (h[:,5]==0).all() and (h[:,:5]==h[:,4::-1]).all()
    g0=h[:,0];g1=h[:,1]-4*g0;g2=h[:,2]-6*g0-2*g1
    assert (g0>0).all() and (g2>0).all()
    dis=g1*g1-4*g0*g2
    if len(dis) and min(dis)<0:
        i=np.argmin(dis);print("HIT",hex(int(masks[active[5][:,0]!=0][i])),h[i],dis[i],flush=True);raise SystemExit
    return (len(h),int(min(dis)) if len(dis) else 10**18)
num=0;least=10**18
hyp=[s&~1 for s in by[4]]
for a in A:
    inside=a<<1;n=a.bit_count()
    if n<4:continue
    ix=[i+1 for i in range(15) if (a>>i)&1]
    stab=[p for p in L if all(inside&(1<<p[i]) for i in ix)]
    gs=generators(stab)+[tuple(x^(1<<i) for x in range(16)) for i in range(4)]
    B=orbit_partition(16,gs)
    masks=[inside|(b<<16) for b in B if b and b.bit_count()<=n+1]
    masks=[m for m in masks if all((m&y).bit_count()<=n for y in hyp)]
    for j in range(0,len(masks),256):
        count,minimum=solve(masks[j:j+256]);num+=count;least=min(least,minimum)
print('exhaustive binary rank 5, marked maximum-cardinality hyperplane orbit representatives:',num,'minimum discriminant:',least,'seconds',round(time.monotonic()-T,1))
```
