```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import isqrt, gcd
import base64, hashlib, struct, time, zlib
import numpy as np

# Reopen the coarse leaf with the largest exactly enumerated in-domain
# midpoint (turn 11). Do not replace its continuous box by more samples.
# Try to certify that leaf, then all orientation roots of the same KZ box.
S=8192
W=576*64
L=[t for t in product((-1,0,1),repeat=3) if t>(0,0,0)]
L += [tuple(-x for x in t) for t in L]
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def cross(x,y): return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def ceildiv(x,y): return -((-x)//y)

rules=set()
for i in range(13):
    ms=[j for j in range(26) if dot(L[i],L[j])==1]
    for m in combinations(ms,3):
        if dot(L[m[0]],cross(L[m[1]],L[m[2]])):
            rules.update([((i,),m),(m,(i,))])
for p in combinations(range(26),2):
    if p>tuple(sorted((i+13)%26 for i in p)):continue
    ms=[j for j in range(26) if all(dot(L[i],L[j])==1 for i in p)]
    rules.update((p,m) for m in combinations(ms,2))
rules=sorted(rules)
def gramtests(p,m):
    assert all(dot(L[i],L[j])==1 for i in p for j in m)
    if len(p)==len(m)==2:
        for side,group in enumerate((p,m)):
            a,b=(L[i] for i in group)
            yield side,a,sub(a,b)
            yield side,b,sub(b,a)
    else:
        side=int(len(m)==1)
        n=L[(p,m)[side][0]]
        v=[L[i] for i in (m,p)[side]]
        d=dot(v[0],cross(v[1],v[2]))
        assert d
        for i in range(3):
            c=cross(v[i-2],v[i-1])
            yield side,n,tuple(t if d>0 else -t for t in c)
rows=[list(gramtests(*r)) for r in rules]
tests=sorted(set(t for row in rows for t in row))
vs=L[:13]+sorted({v for _,a,b in tests for v in (a,b)}-set(L[:13]))
V=np.array(vs,dtype=np.int64).T
gix=[np.array([(j,vs.index(a),vs.index(b)) for j,(s,a,b) in enumerate(tests) if s==side]).T for side in range(2)]
ridx=np.array([[tests.index(t) for t in row]+[len(tests)]*(4-len(row)) for row in rows])
def ids(side,g):
    return [26*side+i for i in g]+[52]*(3-len(g)) if len(g)>1 else [52]*3
rr=np.array([ids(0,p)+ids(1,m) for p,m in rules]).T
signbits=np.array([170,204,240],dtype=np.uint8)
dirs=np.array([(1,i,j) for i,j in product((-1,1),repeat=2)]+list(np.eye(3,dtype=int)),dtype=np.int64)
def admissible(N,c):
    v=[max(0,i,-1-i) for i in c]
    return (N+max(v))**2<=2*N*N and sum(v)<=N
def contract(raw):
    a,b,c,r,s=map(list,raw)
    for it in range(4):
        r[0]=max(r[0],isqrt(max(0,W**2-a[1]**2)))
        a[0]=max(a[0],isqrt(max(0,W**2-r[1]**2)))
        den=W**2-c[1]**2
        t=s[1]**2*W**2
        v=isqrt(t//den)
        r[1]=min(r[1],v+(v*v*den<t))
        c[0]=max(c[0],isqrt(max(0,W**2*(r[0]**2-s[1]**2)//r[0]**2)))
        s[0]=max(s[0],isqrt(r[0]**2*den//W**2))
        # |Te3|^2=b^2+(rc)^2+s^2 >= 1 is necessary.
        s[0]=max(s[0],isqrt(max(0,W**2-max(map(abs,b))**2-(r[1]*c[1])**2//W**2-1)))
        bmin=isqrt(max(0,W**2-s[1]**2-(r[1]*c[1])**2//W**2-1))
        if b[0]>=0:b[0]=max(b[0],bmin)
        elif b[1]<=0:b[1]=min(b[1],-bmin)
        if any(lo>hi for lo,hi in (a,b,c,r,s)):return None
    if s[1]**2*W**2<r[0]**2*(W**2-c[1]**2):return None
    return tuple(map(tuple,(a,b,c,r,s)))

def ceilroots(a):
    assert (a>=0).all() and int(a.max())<2**53
    u=np.sqrt(a).astype(np.int64)
    u+=u*u<a
    assert (u*u>=a).all() and (((u-1)**2<a)|(u==0)).all()
    return u

@lru_cache(maxsize=2048)
def shape(raw):
    bx=contract(raw)
    if bx is None:return None
    a,b,c,r,s=np.array(list(product(*bx)),dtype=np.int64).T[:,:,None]
    n,m,k=V[:,None,:]
    u=W*m-a*n
    parts=[((W*n+a*m+b*k,W),(r*(W*m+c*k),W*W),(s*k,W)),
           ((n,1),(u,r),(W*W*k-W*b*n-c*u,W*s))]
    truth=np.ones(len(tests)+1,dtype=bool)
    bounds=[];norm2=[]
    for group,(ii,p,q) in zip(parts,gix):
        low=np.stack([S*x//y for x,y in group],axis=-1)
        high=np.stack([ceildiv(S*x,y) for x,y in group],axis=-1)
        # Coordinate squared norm is convex in each variable separately
        # (use reciprocal r,s for the dual), hence maximum at a corner.
        n2=(np.maximum(-low[:,:13],high[:,:13])**2).sum(2).max(0)
        if not bounds and int(n2.min())<S*S:return None
        norm2.append(n2)
        l,h=low.min(0),high.max(0)
        lower=np.minimum(np.minimum(l[p]*l[q],l[p]*h[q]),np.minimum(h[p]*l[q],h[p]*h[q]))
        truth[ii]=lower.sum(1)>=0
        bounds.append((l[:13],h[:13]))
    active=np.flatnonzero(truth[ridx].all(1))
    return bx,tuple(np.concatenate(x,axis=0) for x in zip(*bounds)),np.concatenate(norm2),active

def matrix(w,x,y,z):
    return ((w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y)),
            (2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x)),
            (2*(x*z-w*y),2*(y*z+w*x),w*w-x*x-y*y+z*z))
@lru_cache(maxsize=65536)
def orient(N,c):
    x,y,z=[2*t+1 for t in c]; w=2*N
    h=w*w+x*x+y*y+z*z
    A=S*(dirs@np.array(matrix(w,x,y,z),dtype=np.int64))
    return A//h,ceildiv(A,h)

def masks(pos,neg):
    def pack(a,b):
        return np.bitwise_and.reduce(np.where(a,signbits,0).astype(np.uint8)|
                                     np.where(b,~signbits,0).astype(np.uint8),axis=-1)
    p,m=pack(pos,neg),pack(neg,pos)
    return np.concatenate([p[:,:13],m[:,:13],p[:,13:],m[:,13:],
                           np.full((len(p),1),255,dtype=np.uint8)],1)
def matches(B,rr):
    return ((B[...,rr[0]]&B[...,rr[1]]&B[...,rr[2]])!=0)&((B[...,rr[3]]&B[...,rr[4]]&B[...,rr[5]])!=0)

signrules=[]; lookup={}
def splitrule(atom,negative,positive):
    t=(atom,negative,positive)
    if t not in lookup:
        lookup[t]=2000+len(signrules);signrules.append(t)
    return lookup[t]

def evaluate(raw,N,cs):
    st=shape(raw)
    if st is None:return np.full(len(cs),65001,dtype=int)
    _,(l,h),n2,active=st
    out=np.full(len(cs),65000,dtype=int)
    good=np.array([i for i,c in enumerate(cs) if admissible(N,c)],dtype=int)
    if not len(good):return out
    a,b=np.array([orient(N,cs[i]) for i in good]).transpose(1,0,2,3)
    low=0;high=0
    for j in range(3):
        A,B=a[:,:,j,None],b[:,:,j,None]
        X,Y=l[:,j],h[:,j]
        low+=np.minimum(np.minimum(A*X,A*Y),np.minimum(B*X,B*Y))
        high+=np.maximum(np.maximum(A*X,A*Y),np.maximum(B*X,B*Y))
    low=low//S;high=ceildiv(high,S)
    # Minimum angular distance to the eight signed body diagonals is
    # 1-Lipschitz in rotation angle. During a rotation through theta,
    # g=||R v||_1 increases by at most theta*sqrt(3||v||^2-g_start^2)
    # (concavity of cos up to the nearest diagonal). The quaternion cube
    # gives theta <= sqrt(3)/N by normalized quaternion path length.
    gmax=np.maximum(-low[:,:4],high[:,:4]).max(1)
    gmin=np.maximum(0,np.maximum(low[:,:4],-high[:,:4]).max(1))
    rad=ceildiv(ceilroots(3*np.maximum(0,3*n2-gmin*gmin)),N)
    lens=np.minimum(ceilroots(3*n2),gmax+rad)
    i,j=lens[:,:13].argmin(1),lens[:,13:].argmin(1)
    t=np.arange(len(good)); ok=lens[t,i]*lens[t,13+j]<=3*S*S
    out[good]=np.where(ok,1+13*i+j,0)
    live=np.flatnonzero(~ok)
    if not len(live) or not len(active):return out
    e=ceildiv(ceilroots(3*n2),N)
    lo=(low[live,4:]-e).transpose(0,2,1);hi=(high[live,4:]+e).transpose(0,2,1)
    fixed=masks(lo>=0,hi<=0)
    R=rr[:,active]
    yes=matches(fixed,R)
    ix=yes.argmax(1); ok=yes[np.arange(len(ix)),ix]
    out[good[live[ok]]]=170+active[ix[ok]]
    if N<32:return out
    for t in np.flatnonzero(~ok):
        # Split only on uncertain coordinates, including equality in BOTH
        # children. A separate Gram-valid rule must cover each whole child.
        for label,k in zip(*np.nonzero((lo[t]<0)&(hi[t]>0))):
            if np.count_nonzero((lo[t,label]<0)&(hi[t,label]>0))!=1:continue
            side,j=divmod(int(label),13);id=26*side+j
            codes=[]
            for pos in (False,True):
                P=lo[t,label]>=0;M=hi[t,label]<=0
                P[k],M[k]=pos,not pos
                z=fixed[t].copy()
                for ii,pp,mm in ((id,P,M),(id+13,M,P)):
                    z[ii]=np.bitwise_and.reduce(np.where(pp,signbits,0).astype(np.uint8)|
                                                np.where(mm,~signbits,0).astype(np.uint8))
                v=np.flatnonzero(matches(z,R))
                if not len(v):break
                codes.append(int(active[v[0]]))
            if len(codes)==2:
                out[good[live[t]]]=splitrule(3*int(label)+int(k),*codes);break
    return out

root=tuple((a*64,b*64) for a,b in [(216,288),(-288,-216),(144,216),(504,540),(540,560)])
children=list(product((0,1),repeat=3))
def build(roots,maxlev,seconds):
    start=time.monotonic(); layer=roots; chunks=[];stats=Counter();firstgap=None
    for lev in range(maxlev+1):
        ids=np.zeros(len(layer),dtype=np.uint16)
        buckets=defaultdict(list)
        for t,(raw,N,c) in enumerate(layer): buckets[raw,N].append(t)
        for (raw,N),ii in buckets.items():
            for j in range(0,len(ii),128):
                subix=ii[j:j+128]
                ids[subix]=evaluate(raw,N,[layer[k][2] for k in subix])
        stop=(lev==maxlev or time.monotonic()-start>seconds or len(layer)>110000)
        nxt=[]
        for t in np.flatnonzero(ids==0):
            raw,N,c=layer[t]
            if stop:
                if firstgap is None:firstgap=layer[t]
                continue
            bx=shape(raw)[0]
            widths=[f*(b-a) for f,(a,b) in zip((1,1,1,2,2),bx)]
            axis=max(range(5),key=widths.__getitem__)
            if 3*W>=N*widths[axis] and N<1024:
                ids[t]=65105
                nxt.extend((raw,2*N,tuple(2*i+bit for i,bit in zip(c,bits))) for bits in children)
            else:
                lo,hi=raw[axis];m=(bx[axis][0]+bx[axis][1])//2
                if not lo<m<hi:
                    if firstgap is None:firstgap=layer[t]
                    continue
                ids[t]=65100+axis
                nxt.extend((raw[:axis]+(interval,)+raw[axis+1:],N,c) for interval in ((lo,m),(m,hi)))
        stats.update(map(int,ids))
        chunks.append(ids.astype("<u2").tobytes())
        if not nxt:break
        layer=nxt
    summary={name:sum(v for k,v in stats.items() if f(k)) for name,f in [
        ("direct",lambda k:0<k<170),("hull",lambda k:170<=k<2000),("sign-split",lambda k:2000<=k<65000),
        ("chart",lambda k:k==65000),("KZ",lambda k:k==65001),("shape splits",lambda k:65100<=k<65105),
        ("octants",lambda k:k==65105),("gap",lambda k:k==0)]}
    assert len(roots)+summary["shape splits"]+7*summary["octants"]==sum(summary.values())-summary["shape splits"]-summary["octants"]
    data=struct.pack("<I",len(signrules))+b"".join(struct.pack("<HHH",*t) for t in signrules)+b"".join(chunks)
    print("roots",len(roots),"depth",lev,"node counts",summary,"SHA256",hashlib.sha256(data).hexdigest(),
          "packed bytes",len(zlib.compress(data,9)),flush=True)
    if len(zlib.compress(data,9))<4000:print("TREE base85 zlib",base64.b85encode(zlib.compress(data,9)).decode(),flush=True)
    return firstgap

def probe(gap):
    b,N,c=gap
    a,b0,c0,r,s=[F(lo+hi,2*W) for lo,hi in b]
    R=matrix(2*N,*(2*t+1 for t in c))
    B=[[dot(row,t) for row in R] for t in ((1,0,0),(a,r,0),(b0,r*c0,s))]
    from math import lcm
    m=lcm(*(F(x).denominator for v in B for x in v))
    B=[tuple(int(x*m) for x in v) for v in B]
    g=gcd(*(x for v in B for x in v))
    B=[tuple(x//g for x in v) for v in B]
    C=[cross(B[j-2],B[j-1]) for j in range(3)]
    d=dot(B[0],C[0]);assert d>0
    def sv(A,U):
        bds=[min(sum(map(abs,v)) for v in A)*max(map(abs,w))//d for w in U]
        return min((sum(abs(dot(n,row)) for row in zip(*A)),n)
                   for n in product(*(range(-k,k+1) for k in bds)) if n>(0,0,0)),bds
    (p,n),pb=sv(B,C);(q,m),qb=sv(C,B)
    print("First retained gap",gap,"midpoint exact product",F(p*q,d),"certificate B columns, det, minima, labels, bounds:",
          B,d,p,q,n,m,pb,qb,flush=True)

for cs,depth,seconds in [([(-7,-6,1)],22,38),(list(product(range(-8,8),repeat=3)),17,140)]:
    signrules.clear();lookup.clear()
    gap=build([(root,16,c) for c in cs],depth,seconds)
    if gap:probe(gap)
    else:print("This entire continuous root selection closes at exactly 3.",flush=True)
```
