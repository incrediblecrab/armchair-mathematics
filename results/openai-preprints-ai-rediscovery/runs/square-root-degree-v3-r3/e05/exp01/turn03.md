```python
import numpy as np
from itertools import product
from math import comb, sqrt
from scipy.special import bdtr, gammaln

# Search the same selector construction with compound gates: a sequence
# of stationary-mixture transitions only needs to return to its starting
# bias at the END. A cycle's normalized gains multiply; selector bits add
# to the degree recurrence, rather than multiplying its leading coefficient.
def table(n,fn):
    return sum(int(fn(x))<<x for x in range(1<<n))
def grouped(t,x):
    return (t>>(9*(x&7).bit_count()+3*((x>>3)&3).bit_count()+
                ((x>>5)&3).bit_count()))&1
def nine(x):
    p,t=(x>>7)&1,(x>>8)&1
    return p^grouped(0x9fc020100 if p==t else 0xfeed36805,(x&127)^(127*p))
layers=[set() for _ in range(10)]
for n,t in [(9,table(9,nine)),(6,0x7ff8eca8eac8e001),
            (7,table(7,lambda x:grouped(0x9fc020100,x))),
            (7,table(7,lambda x:grouped(0xfeed36805,x))),
            (3,table(3,lambda x:x.bit_count()>=2))]:
    layers[n].add(t)
for n in range(9,0,-1):
    for t in layers[n]:
        for i,b in product(range(n),range(2)):
            lo=(1<<i)-1
            layers[n-1].add(table(n-1,lambda x:(t>>((x&lo)+2*(x&~lo)+(b<<i)))&1))
def deg(n,t):
    v=[(t>>x)&1 for x in range(1<<n)]
    for i in range(n):
        for x in range(1<<n):
            if x>>i&1: v[x]-=v[x^(1<<i)]
    return max((x.bit_count() for x,c in enumerate(v) if c),default=0)

fam=[]
for n,ts in enumerate(layers):
    if not n: continue
    W=[table(n,lambda x:x.bit_count()==k) for k in range(n+1)]
    I=[table(n,lambda x:x>>i&1) for i in range(n)]
    seen=set()
    pp={}
    for t in ts:
        if t in seen:continue
        d=deg(n,t)
        if not d:continue
        orbit={t,((1<<(1<<n))-1)^t}
        for i in range(n):
            orbit|={((u&I[i])>>(1<<i))|((u&~I[i])<<(1<<i)) for u in orbit}
        seen.update(orbit)
        for u in orbit:
            q=tuple((u&w).bit_count() for w in W)
            m=tuple(sorted(tuple((u&W[k+1]&s).bit_count()-(u&W[k]&~s).bit_count()
                                  for k in range(n)) for s in I))
            pp.setdefault((d,q,m),u)
    for d in range(1,6):
        ls=[(q,m,t) for (dd,q,m),t in pp.items() if dd==d]
        if ls:
            qs,ms,tt=zip(*ls)
            fam.append((d,n,np.array(qs),np.array(ms),tt))

def upper(points):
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

ps=np.unique(np.r_[np.arange(1,65)/128, 2.**(-np.arange(8,19))])
N=len(ps)
A=np.zeros((N,N)); which=np.zeros((N,N),int)
degrees=[1,2,3,4,5,6,7,8,9,10,12,16,24,32,48,64,96,128,256,512,1024,4096]
hstore={}
for i,p in enumerate(ps):
    raw={d:[] for d in degrees}
    for d,n,Q,D,tt in fam:
        pq=p**np.arange(n+1)*(1-p)**np.arange(n,-1,-1)
        pd=p**np.arange(n)*(1-p)**np.arange(n-1,-1,-1)
        qq=Q@pq
        mm=np.abs(D@pd).sum(axis=1)
        raw[d]+=zip(qq,mm,((n,hex(t)) for t in tt))
    prev=[(0.,0.,'zero'),(1.,0.,'one')]
    for d in degrees:
        # All d-bit symmetric thresholds, both output orientations.
        ks=np.arange(1,d+1)
        qs=bdtr(d-ks,d,1-p)
        ms=d*np.exp(gammaln(d)-gammaln(ks)-gammaln(d+1-ks)+
                    (ks-1)*np.log(p)+(d-ks)*np.log1p(-p))
        raw[d]+=list(zip(qs,ms,(("thr",d,int(k)) for k in ks)))
        raw[d]+=list(zip(1-qs,ms,(("negthr",d,int(k)) for k in ks)))
        if d<=6:
            # Raw selector coordinate is itself differentiable here.
            raw[d]+=[((1-p)*x+p*u,(1-p)*y+p*v+abs(u-x),("mux",t,s))
                     for x,y,t in prev for u,v,s in prev]
        prev=upper(prev+raw[d])
        xx,yy,_=zip(*prev)
        gains=np.interp(ps,xx,yy)/sqrt(d)
        better=gains>A[i]
        A[i,better]=gains[better]
        which[i,better]=d
        hstore[i,d]=prev

# d=1 identity gives a neutral cycle everywhere. For each nontrivial
# starting edge, use the best return path of up to seven further steps.
L=np.log(A)
dist=np.full((N,N),-np.inf)
np.fill_diagonal(dist,0)
paths={(i,i):[i] for i in range(N)}
best=(-np.inf,None)
for k in range(8):
    scores=np.where(which>1,L+dist.T,-np.inf)
    i,j=np.unravel_index(np.argmax(scores),scores.shape)
    if scores[i,j]>best[0]+1e-13:
        best=(scores[i,j],[i]+paths[j,i])
    z=dist[:,:,None]+L[None,:,:]
    arg=np.argmax(z,axis=1)
    dist=np.max(z,axis=1)
    paths={(i,j):paths[i,arg[i,j]]+[j] for i,j in product(range(N),repeat=2)}
print("best normalized closed product with a nontrivial edge:",np.exp(best[0]))
print("edges:")
for i,j in zip(best[1],best[1][1:]):
    d=which[i,j]
    h=hstore[i,d]
    t=next(t for t in range(1,len(h)) if h[t][0]>=ps[j])
    print("p,r,d,gain/sqrt(d):",ps[i],ps[j],d,A[i,j],"endpoints:",h[t-1:t+1])
print("best stationary ratios by nontrivial degree:")
for d in degrees[1:]:
    vals=[]
    for i,p in enumerate(ps):
        h=hstore[i,d]
        x,y,_=zip(*h)
        vals.append(np.interp(p,x,y)/sqrt(d))
    j=np.argmax(vals)
    print(d,round(vals[j],7),ps[j])
```
