```python
from math import isqrt
from collections import defaultdict
from itertools import groupby
from time import monotonic
import numpy as np

n,d=8279,8276
start=monotonic()
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b
def interval(a,b):
    return ((1<<(b-a+1))-1)<<a
def ranges(m):
    return [(v[0],v[-1]) for _,g in groupby(enumerate(bits(m)),lambda z:z[1]-z[0])
            if (v:=[k for _,k in g])]
def lift(m,ks):
    return sum(1<<ks[j] for j in bits(m))
U=sum(interval(a,b) for a,b in [(463,2068),(2073,3988),(4291,6206),(6211,7816)])
branches=[0]
c=[1]
for j in range(d):
    c.append(-c[-1]*(d-j)//(j+1))
def col(k,p):
    return tuple(c[k-t]%p if 0<=k-t<=d else 0 for t in range(4))
bands={}
for p in range(2,d+1):
    if any(p%j==0 for j in range(2,isqrt(p)+1)):
        continue
    a=d
    h=v=1
    while a:
        v=sum(v<<(h*i) for i in range(a%p+1))
        a//=p
        h*=p
    bands[p]=v|(v<<1)|(v<<2)|(v<<3)

B=1<<15
rep=sum(B**i for i in range(4))
high=(1<<14)*rep
def pack(v):
    return sum(int(x)<<(15*t) for t,x in enumerate(v))
def add(x,y,p):
    z=x+y
    return z-p*(((z+((1<<14)-p)*rep)&high)>>14)
def subs(v,p):
    a=np.empty(1<<len(v),dtype=np.int64)
    a[0]=0
    for i,x in enumerate(v):
        h=1<<i
        a[h:2*h]=add(a[:h],x,p)
    return a
def residual(w,p):
    z=[0]*4
    for k in bits(w&bands[p]):
        for t,x in enumerate(col(k,p)):
            z[t]+=x
    return tuple(-x%p for x in z)

MAXBR=40000
# A reflected assignment has the same last two transformed coordinates
# and opposite first two coordinates as its target. Sort each orbit under
# this involution just once; emit all ordered matches, including fixed points.
def reflected(p,m):
    ks=[k for k in bits(m) if 2*k<n]
    mir=[n-k for k in ks]
    assert set(ks+mir)==set(bits(m))
    vec=[]
    for k in ks:
        a,b,e,f=col(k,p)
        assert col(n-k,p)==(f,e,b,a)
        vec.append(pack([(a+f)%p,(b+e)%p,(b-e)%p,(a-f)%p]))
    h=len(ks)//2
    X,Y=subs(vec[:h],p),subs(vec[h:],p)
    xr=X>>45
    o=np.argsort(Y>>45,kind='stable')
    yr=Y[o]>>45
    yr=np.concatenate((yr,yr+p))
    yp=np.tile(Y[o],2)
    yi=np.tile(o,2)
    xi=np.arange(len(X),dtype=np.int32)
    width=min(p,max(1,(p*(1<<18))//(1<<len(ks))))
    out=[]
    total=0
    for t in range(0,p,width):
        if monotonic()-start>261:
            return None
        w=min(width,p-t)
        low=(t-xr)%p
        lo=yr.searchsorted(low)
        cnt=yr.searchsorted(low+w)-lo
        i=np.repeat(xi,cnt)
        j=lo[i]+np.arange(len(i))-(np.cumsum(cnt)-cnt)[i]
        V=add(X[i],yp[j],p)
        total+=len(V)
        if not len(V):
            continue
        T=((V&~(B*B-1))|((-(V&(B-1)))%p)|(((-((V>>15)&(B-1)))%p)<<15))
        tag=np.minimum(V,T)
        o=np.argsort(tag,kind='stable')
        s=tag[o]
        touched=np.zeros(len(o),dtype=bool)
        same=s[1:]==s[:-1]
        touched[1:] |= same
        touched[:-1] |= same
        touched |= V[o]==T[o]
        sel=o[touched]
        for _,g in groupby(sel,key=lambda u:int(tag[u])):
            ids=list(g)
            by=defaultdict(list)
            for u in ids:
                by[int(V[u])].append(int(i[u])|(int(yi[j[u]])<<h))
            for z,ls in by.items():
                target=(z&~(B*B-1))|((-(z&(B-1)))%p)|(((-((z>>15)&(B-1)))%p)<<15)
                rs=by.get(target,())
                if len(out)+len(ls)*len(rs)>MAXBR:
                    return None
                if rs:
                    left=[lift(a,ks) for a in ls]
                    right=[lift(b,mir) for b in rs]
                    out.extend(a|b for a in left for b in right)
    assert total==1<<len(ks) and 0 in out
    return out

def extend(p,m,old):
    ks=list(bits(m))
    proj={w&bands[p] for w in old}
    tab={w:residual(w,p) for w in proj}
    targets=set(tab.values())
    if targets=={(0,0,0,0)}:
        ex=reflected(p,m)
        if ex is None or len(ex)*len(old)>MAXBR:
            return None
        return [v|w for v in ex for w in old]
    h=min(len(ks),min(23,(len(ks)+(len(targets)-1).bit_length()+1)//2))
    if len(ks)-h>23 or len(targets)*(1<<(len(ks)-h))>1<<29:
        return None
    L=subs([pack(col(k,p)) for k in ks[:h]],p)
    R=subs([pack(col(k,p)) for k in ks[h:]],p)
    o=np.argsort(L,kind='stable')
    A=L[o]
    rr=[(R>>(15*t))&(B-1) for t in range(4)]
    matches={}
    size=0
    for z in targets:
        if monotonic()-start>261:
            return None
        T=sum(((x-y)%p)<<(15*t) for t,(x,y) in enumerate(zip(z,rr)))
        lo=A.searchsorted(T)
        js=np.flatnonzero(A[np.minimum(lo,len(A)-1)]==T)
        end=A.searchsorted(T[js],'right')
        size+=int(np.sum(end-lo[js]))
        if size>MAXBR:
            return None
        matches[z]=[lift(int(a)|(int(j)<<h),ks)
                    for j,e in zip(js,end) for a in o[lo[j]:e]]
    if sum(len(matches[tab[w&bands[p]]]) for w in old)>MAXBR:
        return None
    return [w|a for w in old for a in matches[tab[w&bands[p]]]]

rejected=set()
closed=set()
steps=[]
checkpoint=ranges(U)
while monotonic()-start<248:
    if len(branches)>1:
        occupied=0
        for w in branches:
            occupied |= w
        for p,b in bands.items():
            if p in closed or b&U:
                continue
            closed.add(p)
            if not occupied&b:
                continue
            old=len(branches)
            vals={w&b for w in branches}
            ok={v for v in vals if residual(v,p)==(0,0,0,0)}
            branches=[w for w in branches if (w&b) in ok]
            if len(branches)!=old:
                print("closed-band filter",p,old,len(branches),flush=True)
    if branches==[0]:
        checkpoint=ranges(U)
    options=[]
    for p,b in bands.items():
        if p<=d//3 or not (m:=b&U):
            continue
        h=m.bit_count()
        if h>62 or (p,m,len(branches)) in rejected:
            continue
        options.append((h,-p,m))
    if not options:
        break
    h,pp,m=min(options)
    p=-pp
    before=len(branches)
    ans=extend(p,m,branches)
    if ans is None:
        rejected.add((p,m,before))
        print("deferred intact",p,h,before,"seconds",round(monotonic()-start,1),flush=True)
        continue
    assert 0 in ans and len(ans)==len(set(ans))
    for w in ans[:5]:
        assert residual(w,p)==(0,0,0,0)
    U &= ~m
    branches=ans
    closed.add(p)
    steps.append((p,h,before,len(ans)))
    if h>=42 or before>1 or len(ans)>1:
        print("join",steps[-1],"seconds",round(monotonic()-start,1),flush=True)

print("all completed joins",steps)
print("remaining unassigned",U.bit_count(),ranges(U),"branches",len(branches))
if len(branches)<=12:
    print("assigned supports",[list(bits(w)) for w in branches])
print("last all-zero checkpoint",checkpoint if branches!=[0] else ranges(U))
print("next large-prime joins",sorted(((U&b).bit_count(),p) for p,b in bands.items()
                                      if p>d//3 and U&b)[:15])
print("seconds",round(monotonic()-start,2))
```
