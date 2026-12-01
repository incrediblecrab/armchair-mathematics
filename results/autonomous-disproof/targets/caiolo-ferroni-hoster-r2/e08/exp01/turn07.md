```python
from functools import cache
from itertools import groupby
from math import comb, factorial, log, exp
from fractions import Fraction as Q
from collections import Counter
import numpy as np

# Remove the previous restrictions on dim W, the number of branches, and
# their multiplicities. Test every dimension pattern of ranks 5 through 15.
R = 15
BASE = 1 << (256 * factorial(R) * 4**R).bit_length()

@cache
def G(q,n,k):
    return 1 if k==0 or k==n else G(q,n-1,k-1)+q**k*G(q,n-1,k)

@cache
def edge(e,last=False):
    a=e-int(last)
    return tuple((-1)**(e+j+1)*comb(a-j,j) for j in range(a//2+1))

def add(f,g,c=1,i=0):
    for j,y in enumerate(g): f[i+j]+=c*y

def muladd(f,g,h,c=1):
    for i,x in enumerate(g): add(f,h,c*x,i)

@cache
def proj(q,b):
    if not b: return (((),1),)
    out=Counter()
    for v,z in proj(q,b[:-1]):
        for k in range(b[-1]+1):
            u=tuple(sorted(v+(k,))) if k else v
            out[u]+=z*G(q,b[-1],k)
    return tuple(out.items())

@cache
def B(q,D,b):
    r=D+sum(b)
    ans=list(edge(r,True)); by={}
    for v,z in proj(q,b):
        Y=sum(b)-sum(v)
        for h in range(D+1):
            e=D-h+Y
            if not 0<e<r: continue
            if e not in by: by[e]=[0]*((r-e-1)//2+1)
            add(by[e],B(q,h,v),z*G(q,D,h)*q**(h*Y))
    for e,g in by.items(): muladd(ans,edge(e),g)
    return tuple(ans)

@cache
def C(q,D,b):
    ans=list(B(q,D,b))
    for u in range(1,D+1): muladd(ans,edge(u),B(q,D-u,b),-G(q,D,u))
    return tuple(ans)

def corners(q,D,b):
    c0,c1,c2,c3=(C(q,D-j,b) for j in range(4))
    a=list(c0); muladd(a,edge(3),c3)
    p,l,i=([0]*len(a) for _ in range(3))
    add(p,c1); muladd(p,edge(2),c3)
    muladd(l,edge(2),c2); muladd(l,edge(2),c3)
    add(i,c2); add(i,c3)
    N=q*q+q+1; h=q+1
    return (tuple(h*x for x in c0),)+tuple(
        tuple(h*x+N*j*y+sec*h*N*(z+j*w) for x,y,z,w in zip(a,p,l,i))
        for j,sec in ((0,0),(1,0),(2,1),(q+1,1)))

def decode(z):
    # The chain-norm bound r!4^r, and corner multiplier <=74, do not
    # depend on the number of branch blocks.
    v=[]
    while z:
        z,a=divmod(z,BASE)
        if 2*a>=BASE: z+=1; a-=BASE
        v.append(a)
    return tuple(v or [0])

def hor(p,q):
    s=0
    for z in reversed(p): s=q*s+z
    return s

def shift(p,a):
    h=[p[-1]]
    for z in p[-2::-1]:
        h=[z+a*h[0]]+[x+a*y for x,y in zip(h,h[1:])]+[h[-1]]
    return h

def pos(p,a,b):
    if hor(p,a)<=0 or (b is None and p[-1]<=0): return False
    if b is not None and hor(p,b)<=0: return False
    def bound(co,lo,hi):
        s=0
        for z in reversed(co):
            if s<0 and hi is None: return False
            s=z+(lo if s>=0 else hi)*s
        return s>0
    return bound(p,a,b) or bound(shift(p,a),0,None if b is None else b-a)

def evaluated(f,j,v,c):
    m=len(f)-1; n,d=c.numerator,c.denominator
    shifts=[v*k+max(0,-v*m) for k in range(m+1)]
    s=[0]*max(i+len(h) for i,h in zip(shifts,f))
    for k,(i,h) in enumerate(zip(shifts,f)):
        add(s,h,(-1)**(j+k)*n**k*d**(m-k),i)
    while len(s)>1 and s[-1]==0: s.pop()
    return s

def experiment(r,D,br):
    fs=tuple(tuple(decode(z) for z in f) for f in corners(BASE,D,br))
    assert tuple(tuple(hor(p,2) for p in f) for f in fs)==corners(2,D,br)
    assert max(len(p)-1 for f in fs for p in f)<=comb(r,2)+4
    m=(r-1)//2

    @cache
    def bands(q):
        roots=[]
        for f in fs:
            vals=[hor(p,q) for p in f]
            if min(vals[0],vals[-1])<=0: return None
            scale=max(map(abs,vals))
            rr=np.roots([(-1)**k*float(vals[k]/scale) for k in range(m,-1,-1)])
            if len(rr)!=m or any(z.real<=0 or abs(z.imag)>1.e-6*z.real for z in rr):
                return None
            roots.append(sorted(z.real for z in rr))
        return [(max(w[j] for w in roots),min(w[j+1] for w in roots))
                for j in range(m-1)]

    def cert(a,b):
        if not all(pos(f[k],a,b) for f in fs for k in (0,-1)): return None
        anchors=(a,2**28 if b is None else b)
        bs=[bands(x) for x in anchors]
        if any(z is None for z in bs): return None
        opts=[]
        for j in range(1,m):
            possible=[]
            for v in (0,1,2,3,4,-1):
                lo=max(z[j-1][0]/float(x)**v for x,z in zip(anchors,bs))
                hi=min(z[j-1][1]/float(x)**v for x,z in zip(anchors,bs))
                if not 0<lo<hi: continue
                gap=log(hi)-log(lo)
                for k,frac in enumerate((.5,.3,.7,.1,.9)):
                    val=exp(log(lo)+frac*gap)
                    for den in (16,1024,2**24,2**64):
                        c=Q(val).limit_denominator(den)
                        if lo<float(c)<hi:
                            possible.append((-gap,k,c.denominator,v,c))
                            break
            opts.append(sorted(set(possible)))
        @cache
        def passes(j,v,c):
            return all(pos(evaluated(f,j,v,c),a,b) for f in fs)
        def search(ans):
            j=len(ans)+1
            if j==m: return tuple(ans)
            for _,__,___,v,c in opts[j-1]:
                if ans:
                    w,h=ans[-1]
                    if b is None and w>v: continue
                    if any(h*Q(x)**w>=c*Q(x)**v for x in
                           ((a,) if b is None else (a,b))): continue
                if passes(j,v,c):
                    z=search(ans+[(v,c)])
                    if z is not None: return z
            return None
        return search([])

    for a in (2,4,8,16,32,64,128,256,512,1024,4096,16384):
        tail=cert(a,None)
        if tail is not None: break
    else: return None,("no ray",bands(2**28))
    finite=[]
    def cover(l,h,depth=0):
        s=cert(l,h)
        if s is not None:
            finite.append((l,h,s)); return True
        if depth>=5: return False
        mid=Q(l+h,2)
        return cover(l,mid,depth+1) and cover(mid,h,depth+1)
    l=2
    while l<a:
        h=min(2*l,a)
        if not cover(l,h): return None,("uncovered interval",l,h,a)
        l=h
    return (a,tail,finite),None

@cache
def parts(n,lo=1):
    if n==0: return ((),)
    return tuple((j,)+b for j in range(lo,n+1) for b in parts(n-j,j))

for r in range(5,R+1):
    count=0; starts=Counter(); slabs=0; unresolved=[]
    for D in range(3,r-1):
        for br in parts(r-D):
            if len(br)<2: continue
            count+=1
            res,why=experiment(r,D,br)
            if res is None:
                unresolved.append((D,br,why))
                continue
            a,tail,finite=res
            starts[a]+=1; slabs+=len(finite)
            if (r,D,br) in ((9,3,(1,1,1,1,1,1)),(13,3,(1,1,1,1,2,4))):
                print("sample (r,d,b), all-q ray and slabs:",(r,D,br),res,flush=True)
    print("r, branch patterns, certified for every q>=2, ray starts, finite slabs, unresolved:",
          r,count,sum(starts.values()),dict(starts),slabs,len(unresolved),unresolved[:5],flush=True)
```
