```python
from fractions import Fraction as F
from collections import Counter
from itertools import product
from functools import lru_cache
from math import sqrt
import numpy as np

# Compose two types of inner gates in different positions of one outer
# gate. The two types need not have the same output bias, degree, or gain.
# This still gives ordinary candidate gates g,h for the stationary selector.
def table(n,fn):
    return sum(int(fn(x))<<x for x in range(1<<n))
def grouped(t,x):
    return t>>(9*(x&7).bit_count()+3*((x>>3)&3).bit_count()+((x>>5)&3).bit_count())&1
G,H=0x9fc020100,0xfeed36805
def nine(x):
    p,t=(x>>7)&1,(x>>8)&1
    return p^grouped(G if p==t else H,(x&127)^(127*p))
seeds=[(9,table(9,nine)),(7,table(7,lambda x:grouped(G,x))),
       (7,table(7,lambda x:grouped(H,x))),(6,0x7ff8eca8eac8e001),
       (4,table(4,lambda x:(x&1)^((x>>(2+((x^(x>>1))&1)))&1))),
       (3,table(3,lambda x:x.bit_count()>=2))]
def mob(n,t):
    v=[(t>>x)&1 for x in range(1<<n)]
    for i in range(n):
        for x in range(1<<n):
            if x>>i&1:v[x]-=v[x^(1<<i)]
    return [(x,c) for x,c in enumerate(v) if c]
def sub(n,t,i,b):
    low=(1<<i)-1
    return table(n-1,lambda x:t>>((x&low)+2*(x&~low)+(b<<i))&1)
layers=[set() for _ in range(10)]
for n,t in seeds:layers[n].add(t)
for n in range(9,0,-1):
    for t in layers[n]:
        for i,b in product(range(n),range(2)):
            layers[n-1].add(sub(n,t,i,b))
inner={}
for n,ts in enumerate(layers):
    W=[table(n,lambda x:x.bit_count()==k) for k in range(n+1)]
    I=[table(n,lambda x:(x>>i)&1) for i in range(n)]
    seen=set()
    for t in ts:
        if t in seen:continue
        d=max((s.bit_count() for s,c in mob(n,t)),default=0)
        orbit={t,((1<<(1<<n))-1)^t}
        for i in range(n):
            orbit|={((v&I[i])>>(1<<i))|((v&~I[i])<<(1<<i)) for v in orbit}
        seen.update(orbit)
        for v in orbit:
            Q=tuple((v&w).bit_count() for w in W)
            D=tuple(sorted(tuple((v&s&W[k+1]).bit_count()-(v&~s&W[k]).bit_count()
                                 for k in range(n)) for s in I))
            inner.setdefault((d,n,Q,D),(n,v))
def hull(pts):
    top={}
    for x,y,t in pts:
        if x not in top or y>top[x][0]:top[x]=y,t
    h=[]
    for x,(y,t) in sorted(top.items()):
        while len(h)>1:
            a,b,_=h[-2];c,e,_=h[-1]
            if (e-b)*(x-c)>(y-e)*(c-a):break
            h.pop()
        h.append((x,y,t))
    return h
def inners(p):
    a,b=p.as_integer_ratio()
    U=b**9
    raw=[[] for _ in range(6)]
    for (d,n,Q,D),t in inner.items():
        w=[a**k*(b-a)**(n-k) for k in range(n+1)]
        z=[a**k*(b-a)**(n-1-k) for k in range(n)]
        q=sum(x*y for x,y in zip(Q,w))*(U//b**n)
        m=sum(abs(sum(x*y for x,y in zip(row,z))) for row in D)*(U//b**max(n-1,0))
        raw[d].append((q,m,(d,t)))
    prev=[]; out={}
    for group in raw:
        prev=hull(prev+group)
        for q,m,(d,t) in prev:
            key=q,m
            if key not in out or d<out[key][0]:out[key]=d,t
    return [(F(q,U),F(m,U),d,t) for (q,m),(d,t) in out.items()]

def sparse(C):
    return tuple(sorted((u,v,c) for (u,v),c in C.items() if c))
def desc(n,terms,bank):
    # The degree cap must be taken BEFORE aggregating coefficients:
    # distinct monomials of one bidegree can cancel on the bias diagonal.
    supp=set(); Q=Counter(); D=[Counter() for _ in range(n)]
    for s,c in terms:
        a=(s&bank).bit_count();b=s.bit_count()-a
        supp.add((a,b));Q[a,b]+=c
        while s:
            j=s&-s;s-=j
            e=int(bool(j&bank))
            D[j.bit_length()-1][a-e,b-1+e]+=c
    A=tuple(sorted(Counter(sparse(D[i]) for i in range(n) if bank>>i&1).items()))
    B=tuple(sorted(Counter(sparse(D[i]) for i in range(n) if not(bank>>i&1)).items()))
    return tuple(sorted(supp)),sparse(Q),A,B

outer=list(seeds)
for n,t in seeds[:4]:
    for i,b in product(range(n),range(2)):outer.append((n-1,sub(n,t,i,b)))
for n in range(2,8):
    for k in range(1,n+1):outer.append((n,table(n,lambda x:x.bit_count()>=k)))
rng=np.random.default_rng(917)
archive={}
for n,t in dict.fromkeys(outer):
    flips=([0]+[1<<i for i in range(n)]+[int(x) for x in rng.integers(1<<n,size=4)]
           if (n,t) in seeds else [0])
    for flip in set(flips):
        v=table(n,lambda x:t>>(x^flip)&1)
        terms=mob(n,v)
        for bank in range(1,1<<n,2):
            sig=desc(n,terms,bank)
            archive.setdefault(sig,(n,v,bank))
sigs=list(archive)
print("inner profiles",len(inner),"outer partition signatures",len(sigs),flush=True)

def scan(p):
    P=inners(p); N=len(P)
    X=np.repeat([float(x) for x,_,_,_ in P],N); Y=np.tile([float(x) for x,_,_,_ in P],N)
    mx=np.repeat([float(y) for _,y,_,_ in P],N); my=np.tile([float(y) for _,y,_,_ in P],N)
    dx=np.repeat([d for _,_,d,_ in P],N); dy=np.tile([d for _,_,d,_ in P],N)
    pw={(i,j):X**i*Y**j for i in range(10) for j in range(10-i)}
    @lru_cache(maxsize=2400)
    def ev(poly):
        return sum((c*pw[a,b] for a,b,c in poly),np.zeros(len(X)))
    @lru_cache(None)
    def deg(supp):
        return np.maximum.reduce([a*dx+b*dy for a,b in supp])
    bins=2049
    best=np.full(46*bins,-np.inf)
    tag=np.full(46*bins,-1,dtype=np.int64)
    xval=np.zeros(46*bins)
    for k,(sp,Q,A,B) in enumerate(sigs):
        d=deg(sp);q=ev(Q)
        m=mx*sum(t*np.abs(ev(r)) for r,t in A)+my*sum(t*np.abs(ev(r)) for r,t in B)
        idx=d*bins+np.rint(np.clip(q,0,1)*(bins-1)).astype(int)
        np.maximum.at(best,idx,m)
        j=np.flatnonzero(m==best[idx])
        tag[idx[j]]=k*N*N+j
        xval[idx[j]]=q[j]
    def endpoint(t):
        k,l=divmod(abs(t)-1,N*N)
        i,j=divmod(l,N)
        x,mx,dx,tx=P[i];y,my,dy,ty=P[j]
        sp,Q,A,B=sigs[k]
        def e(poly):return sum(c*x**a*y**b for a,b,c in poly)
        q=e(Q);m=mx*sum(t*abs(e(r)) for r,t in A)+my*sum(t*abs(e(r)) for r,t in B)
        n,v,bank=archive[sigs[k]]
        return (q if t>0 else 1-q),m,(t<0,n,hex(v),bank,
                                       (tx[0],hex(tx[1])),(ty[0],hex(ty[1])))
    prev=[];scores=[]
    for d in range(46):
        sl=slice(d*bins,(d+1)*bins)
        if not np.any(tag[sl]>=0):continue
        pts=[]
        for j in np.flatnonzero(tag[sl]>=0)+d*bins:
            t=int(tag[j])+1
            pts.extend([(xval[j],best[j],t),(1-xval[j],best[j],-t)])
        prev=hull(prev+pts)
        if d<2:continue
        for l,r in zip(prev,prev[1:]):
            if l[0]-1e-14<=float(p)<=r[0]+1e-14:
                x,y,t=endpoint(l[2]);u,v,s=endpoint(r[2])
                if x<=p<=u and x<u:
                    lam=(p-x)/(u-x)
                    g=(1-lam)*y+lam*v
                    scores.append((float(g)/sqrt(d),d,g,lam,t,s))
                    break
    return max(scores,key=lambda a:a[0]),max((z for z in scores if z[1]>=6),key=lambda a:a[0])
overall=[]
for p in [F(1,16),F(1,8),F(3,16),F(1,4),F(9,32),F(5,16),F(3,8),F(7,16),F(1,2)]:
    z,w=scan(p);overall.append((w,p))
    print("p",p,"best (ratio, degree, exact gain)",z[:3],"degree>=6",w[:3],flush=True)
    if z[2]**2>z[1]:
        print("EXACT STRICT WITNESS",p,z,flush=True)
        break
print("best degree>=6 with exact mixture and gate encodings:",max(overall,key=lambda v:v[0][0]))
```
