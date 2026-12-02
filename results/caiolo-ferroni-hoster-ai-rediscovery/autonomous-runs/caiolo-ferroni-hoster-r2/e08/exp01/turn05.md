```python
from functools import cache
from itertools import product, combinations_with_replacement
from collections import Counter
from fractions import Fraction as Q
from math import comb, prod, factorial, log, exp
import numpy as np

# Interpolate the corner coefficients themselves in Z[q]. In particular,
# evaluating at t=-n*q^v/d always uses the same denominator d, even when
# d and q have a common factor. Sample-dependent denominator reduction
# would invalidate a polynomial-in-q positivity test.

@cache
def G(q,n,k):
    if k==0 or k==n: return 1
    return G(q,n-1,k-1)+q**k*G(q,n-1,k)

@cache
def edge(e,last=False):
    n=e-int(last)
    return tuple((-1)**(e+j+1)*comb(n-j,j) for j in range(n//2+1))

def add(f,g,c):
    for j,z in enumerate(g): f[j]+=c*z

def madd(f,g,h,c=1):
    for i,x in enumerate(g): add_at(f,h,i,c*x)

def add_at(f,g,i,c):
    for j,y in enumerate(g): f[i+j]+=c*y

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
    add(p,c1,1); madd(p,edge(2),c3)
    madd(l,edge(2),c2); madd(l,edge(2),c3)
    add(i,c2,1); add(i,c3,1)
    N=q*q+q+1; k=q+1
    return (tuple(k*x for x in c0),)+tuple(
        tuple(k*x+N*j*y+(k*N*(z+j*w) if j>=2 else 0)
              for x,y,z,w in zip(a,p,l,i)) for j in (0,1,2,q+1))

def trim(f):
    while len(f)>1 and f[-1]==0: f.pop()
    return tuple(f)

def hor(f,q):
    v=0
    for z in reversed(f): v=q*v+z
    return v

@cache
def falling(k):
    if not k: return (1,)
    f=falling(k-1); z=[0]+list(f)
    add(z,f,1-k)
    return tuple(z)

def interpolate(y):
    f=[0]*len(y); j=0
    while any(y):
        a,b=divmod(y[0],factorial(j))
        assert not b
        if a: add(f,falling(j),a)
        y=[v-u for u,v in zip(y,y[1:])]; j+=1
    return trim(f)

def field_polys(r,d,b):
    # A flag with given ranks has count at most the full ambient complete
    # flag count, of q-degree binom(r,2). There are finitely many rank sets.
    # This bounds B and C; the scaled virtual-corner weights add <=4.
    D=comb(r,2)+4
    vals=[corners(q,d,b) for q in range(D+1)]
    fs=tuple(tuple(interpolate(col) for col in zip(*corner)) for corner in zip(*vals))
    assert tuple(tuple(hor(p,D+7) for p in f) for f in fs)==corners(D+7,d,b)
    return fs

def shift(f,a):
    # Coefficients of f(a+s).
    z=[f[-1]]
    for x in f[-2::-1]:
        z=[x+a*z[0]]+[z[j-1]+a*z[j] for j in range(1,len(z))]+[z[-1]]
    return z

def positive(f,a,b):
    # Exact on success. Use a Horner lower bound over [a,b], then the
    # same bound in the shifted variable. b=None denotes infinity.
    if hor(f,a)<=0: return False
    if b is None and f[-1]<=0: return False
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
        add_at(out,h,i,(-1)**(j+k)*n**k*d**(m-k))
    return trim(out)

def experiment(r,d,br):
    fs=field_polys(r,d,br); m=(r-1)//2
    @cache
    def bands(q):
        roots=[]
        for f in fs:
            vals=[hor(p,q) for p in f]
            if min(vals[0],vals[-1])<=0: return None
            scale=max(map(abs,vals))
            # Only proposes rationals. A positive result never depends on
            # this approximation, nor on separation of floating-point roots.
            rr=np.roots([(-1)**k*(vals[k]/scale) for k in range(m,-1,-1)])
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
                lo=max(z[j-1][0]/x**v for x,z in zip(anchors,bs))
                hi=min(z[j-1][1]/x**v for x,z in zip(anchors,bs))
                if not 0<lo<hi: continue
                gap=log(hi)-log(lo)
                for k,frac in enumerate((.5,.3,.7,.1,.9)):
                    val=exp(log(lo)+frac*gap)
                    for den in (16,1024,2**24):
                        c=Q(float(val)).limit_denominator(den)
                        if lo<float(c)<hi:
                            possible.append((-gap,k,c.denominator,v,c))
                            break
            opts.append(sorted(set(possible)))
        def ordered(u,w):
            v,c=u; h,e=w
            if b is None and v>h: return False
            return all(c*Q(x)**v<e*Q(x)**h for x in
                       ((a,) if b is None else (a,b)))
        def recur(ans):
            j=len(ans)+1
            if j==m: return tuple(ans)
            for _,__,___,v,c in opts[j-1]:
                if ans and not ordered(ans[-1],(v,c)): continue
                if all(positive(signed(f,j,v,c),a,b) for f in fs):
                    hit=recur(ans+[(v,c)])
                    if hit is not None: return hit
            return None
        return recur([])

    ray=None
    for start in (2,4,8,16,32,64,128,256,512,1024,4096,16384):
        ray=cert(start,None)
        if ray is not None: break
    if ray is None: return None,("no ray",bands(2**32))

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

for r in (9,10,11,12):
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
          r,passed,dict(starts),slabs,len(unresolved),unresolved[:3],flush=True)
```
