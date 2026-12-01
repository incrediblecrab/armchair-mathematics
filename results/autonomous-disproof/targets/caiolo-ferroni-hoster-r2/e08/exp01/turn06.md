```python
from functools import cache
from itertools import product, combinations_with_replacement
from collections import Counter
from fractions import Fraction as Q
from math import comb, prod, factorial, exp, log
import numpy as np

@cache
def G(q,n,k):
    if k==0 or k==n: return 1
    return G(q,n-1,k-1)+q**k*G(q,n-1,k)

@cache
def edge(e,last=False):
    n=e-int(last)
    return tuple((-1)**(e+j+1)*comb(n-j,j) for j in range(n//2+1))

def add(f,g,c=1,i=0):
    for j,y in enumerate(g): f[i+j]+=c*y

def madd(f,g,h,c=1):
    for i,x in enumerate(g): add(f,h,c*x,i)

@cache
def rem(q,b):
    cnt=Counter()
    for v in product(*(range(k+1) for k in b)):
        cnt[tuple(sorted(t for t in v if t))]+=prod(G(q,n,k) for n,k in zip(b,v))
    return [(v,sum(b)-sum(v),s) for v,s in cnt.items()]

@cache
def B(q,D,b):
    r=D+sum(b)
    ans=list(edge(r,True)); groups={}
    for v,Y,mult in rem(q,b):
        for h in range(D+1):
            e=D-h+Y
            if not 0<e<r: continue
            if e not in groups: groups[e]=[0]*((r-e-1)//2+1)
            add(groups[e],B(q,h,v),mult*G(q,D,h)*q**(h*Y))
    for e,g in groups.items(): madd(ans,edge(e),g)
    return tuple(ans)

@cache
def C(q,D,b):
    ans=list(B(q,D,b))
    for u in range(1,D+1): madd(ans,edge(u),B(q,D-u,b),-G(q,D,u))
    return tuple(ans)

def corners(q,d,b):
    c0,c1,c2,c3=[C(q,d-j,b) for j in range(4)]
    a=list(c0); madd(a,edge(3),c3)
    p,l,i=([0]*len(a) for _ in range(3))
    add(p,c1); madd(p,edge(2),c3)
    madd(l,edge(2),c2); madd(l,edge(2),c3)
    add(i,c2); add(i,c3)
    N=q*q+q+1; k=q+1
    # The full-line corner is formally a secant even at the interpolation
    # value q=0. Testing j>=2 there caused the preceding divisibility error.
    return (tuple(k*x for x in c0),)+tuple(
        tuple(k*x+N*j*y+sec*k*N*(z+j*w) for x,y,z,w in zip(a,p,l,i))
        for j,sec in ((0,0),(1,0),(2,1),(q+1,1)))

def hor(f,q):
    z=0
    for a in reversed(f): z=q*z+a
    return z

R=13
M=factorial(R)*4**R
BASE=1<<(256*M).bit_length()
def decode(z):
    out=[]
    while z:
        z,a=divmod(z,BASE)
        if 2*a>=BASE: a-=BASE; z+=1
        out.append(a)
    return tuple(out or [0])

def field_polys(r,d,b):
    # Bound for signed base decoding: the bivariate coefficient l1 norm of
    # each B or C is <= r!4^r. At q=1, Gaussian multiplicities reduce to
    # ordinary binomials; the chains are among the <= r!2^(r-1) Boolean
    # chains. Each product of edge norms is <= 2^r. C omits chains whose
    # first edge has zero branch projection. Thus the respective affine
    # row norms are <= (4,3,4,2)*M, and every scaled corner norm <=74*M.
    fs=tuple(tuple(decode(z) for z in f) for f in corners(BASE,d,b))
    assert max(len(p)-1 for f in fs for p in f)<=comb(r,2)+4
    for q in (0,2,13):
        assert tuple(tuple(hor(p,q) for p in f) for f in fs)==corners(q,d,b)
    return fs

def shift(f,a):
    z=[f[-1]]
    for x in f[-2::-1]:
        z=[x+a*z[0]]+[z[j-1]+a*z[j] for j in range(1,len(z))]+[z[-1]]
    return z

def positive(f,a,b):
    if hor(f,a)<=0 or (b is None and f[-1]<=0): return False
    if b is not None and hor(f,b)<=0: return False
    def bound(co,lo,hi):
        s=0
        for z in reversed(co):
            if s<0 and hi is None: return False
            s=z+(lo if s>=0 else hi)*s
        return s>0
    return bound(f,a,b) or bound(shift(f,a),0,None if b is None else b-a)

def signed(f,j,v,c):
    m=len(f)-1; n,d=c.numerator,c.denominator
    offsets=[v*k+max(0,-v*m) for k in range(m+1)]
    out=[0]*max(i+len(h) for i,h in zip(offsets,f))
    for k,(i,h) in enumerate(zip(offsets,f)):
        add(out,h,(-1)**(j+k)*n**k*d**(m-k),i)
    while len(out)>1 and out[-1]==0: out.pop()
    return out

def experiment(r,d,br):
    fs=field_polys(r,d,br); m=(r-1)//2
    @cache
    def bands(q):
        roots=[]
        for f in fs:
            vals=[hor(p,q) for p in f]
            if min(vals[0],vals[-1])<=0: return None
            scale=max(map(abs,vals))
            rr=np.roots([(-1)**k*float(vals[k]/scale) for k in range(m,-1,-1)])
            if any(z.real<=0 or abs(z.imag)>1.e-6*z.real for z in rr): return None
            roots.append(sorted(z.real for z in rr))
        return [(max(w[j] for w in roots),min(w[j+1] for w in roots))
                for j in range(m-1)]

    def cert(a,b):
        if not all(positive(f[h],a,b) for f in fs for h in (0,-1)): return None
        anchors=[a,b if b is not None else 2**32]
        bs=[bands(x) for x in anchors]
        if any(z is None for z in bs): return None
        opts=[]
        for j in range(1,m):
            possible=[]
            for v in (0,1,2,3,-1):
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
        def ordered(u,w):
            v,c=u; h,e=w
            if b is None and v>h: return False
            return all(c*Q(x)**v<e*Q(x)**h for x in
                       ((a,) if b is None else (a,b)))
        @cache
        def passes(j,v,c):
            return all(positive(signed(f,j,v,c),a,b) for f in fs)
        def recur(ans):
            j=len(ans)+1
            if j==m: return tuple(ans)
            for _,__,___,v,c in opts[j-1]:
                if ans and not ordered(ans[-1],(v,c)): continue
                if passes(j,v,c):
                    hit=recur(ans+[(v,c)])
                    if hit is not None: return hit
            return None
        return recur([])

    for start in (2,4,8,16,32,64,128,256,512,1024,4096,16384):
        ray=cert(start,None)
        if ray is not None: break
    else: return None,("no ray",bands(2**32))

    finite=[]
    def cover(a,b,depth=0):
        s=cert(a,b)
        if s is not None:
            finite.append((a,b,s)); return True
        if depth>=6: return False
        mid=Q(a+b,2)
        return cover(a,mid,depth+1) and cover(mid,b,depth+1)
    a=2
    while a<start:
        b=min(2*a,start)
        if not cover(a,b): return None,("uncovered slab",a,b,start,ray)
        a=b
    return (start,ray,finite),None

for r in range(9,R+1):
    passed=0; starts=Counter(); slabs=0; unresolved=[]
    for d in range(3,min(7,r-2)+1):
        for k in (2,3):
            for br in combinations_with_replacement(range(1,r-d),k):
                if sum(br)!=r-d: continue
                result,why=experiment(r,d,br)
                if result is None: unresolved.append((d,br,why)); continue
                start,ray,finite=result
                passed+=1; starts[start]+=1; slabs+=len(finite)
                if (r,d,br) in ((9,3,(1,5)),(9,3,(1,2,3)),(11,7,(1,3))):
                    print("sample: r,d,branches,ray-start,(v,c), finite slabs:",
                          r,d,br,start,ray,finite,flush=True)
    print("r, certified all real q>=2, ray starts, finite slabs, unresolved:",
          r,passed,dict(starts),slabs,len(unresolved),unresolved[:5],flush=True)
```
