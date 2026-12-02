```python
from math import comb, lcm
from functools import cache
from fractions import Fraction
import sympy as sp

def C(n,j):
    return comb(n,j) if 0 <= j <= n else 0

def block(p,f,m,l):
    for i,x in enumerate(f):
        for j in range(i,i+l):
            p[j] += m*x

@cache
def B(i):
    if not i: return (1,)
    p=[0]*(i+1)
    for j in range(i):
        e=i-j
        block(p,B(j),(-1)**(e+1)*C(i,j),e+1)
    return tuple(p)

@cache
def A(c,j):
    if c==1: return B(j)
    h=c-1+j
    p=[0]*(h+1)
    for u in range(h):
        e=h-u
        cnt=C(c+j,u)-c*C(j,u-c+1)-C(j,u-c)
        block(p,B(u),(-1)**(e+1)*cnt,e+1)
    for b in range(j):
        block(p,A(c,b),(-1)**(j-b+1)*C(j,b),j-b+1)
    return tuple(p)

def gamma(p):
    p=list(p); d=len(p)-1; out=[]
    for j in range(d//2+1):
        v=p[j]; out.append(v)
        for i in range(d-2*j+1): p[i+j]-=v*C(d-2*j,i)
    assert not any(p)
    return tuple(out)

@cache
def terms(r,c):
    out=[]
    for j in range(r if not c else r-c+1):
        p=[0]*r; i=j+c-1 if c else j; e=r-i
        if not c:
            block(p,B(i),(-1)**(e+1),e)
        else:
            block(p,A(c,j),(-1)**(e+1),e)
            block(p,B(i),-c*(-1)**(e+1),e)
            if e>1: block(p,B(i+1),-(-1)**e,e-1)
        out.append(gamma(p))
    return tuple(out)

@cache
def vec(r,n,c):
    return tuple(sum(C(n-c,j)*v for j,v in enumerate(col))
                 for col in zip(*terms(r,c)))

assert vec(5,8,2)==(-20,-303,-168)

@cache
def pack(n,h,I):
    if h>n: return 0
    if I<0 or 2*h-n>I: return 1
    assert I<h
    bd=[C(n,I+1)//C(h,I+1)]
    if h: bd.append(n*pack(n-1,h-1,I-1)//h)
    if n>h: bd.append(n*pack(n-1,h,I)//(n-h))
    if h*h>n*I: bd.append(n*(h-I)//(h*h-n*I))
    return min(bd)

@cache
def mdl(r,n,a):
    k=n-r
    ds=tuple(range(max(a,r+2-a),r+1))
    ub=[]
    for d in ds:
        I=2*d-r-2; J=k-2
        u=min(pack(n,d,I),pack(n,n-d,J))-int(d==a)
        q=r+2-a
        if q>I: u=min(u,pack(n-a,q,I))
        q=r+2-d
        if q>J: u=min(u,pack(a,q,J))
        assert u>=0
        ub.append(u)
    wt=tuple(C(n-d,r+1-d) for d in ds)
    return ds,ub,wt,C(n,r+1)-C(n-a,r+1-a)

def fixed(r,n,v):
    if v[0]<=0: return False
    for a in range(1,r+1):
        ds,ub,wt,cap=mdl(r,n,a)
        base=v[0]+v[a]; loss=[max(0,-v[d]) for d in ds]
        if base<=0: return False
        if sum(u*x for u,x in zip(ub,loss))<base: continue
        for i in sorted(range(len(ds)),key=lambda i:Fraction(loss[i],wt[i]),reverse=True):
            take=min(cap,ub[i]*wt[i])
            base-=take*loss[i]//wt[i]
            cap-=take
            if not cap: break
        if base<=0: return False
    return True

def newton(r,N):
    rows=[]
    for c in range(r+1):
        s=max(0,2*c-r-1); den=C(c,s)
        ds=[tuple(C(n,s)*v for v in vec(r,n,c)) for n in range(N,N+r+1)]
        dif=[]
        while len(ds)>1:
            dif.append(ds[0])
            ds=[tuple(y-x for x,y in zip(a,b)) for a,b in zip(ds,ds[1:])]
        assert not any(ds[0])
        rows.append((dif,den))
    L=lcm(*(den for _,den in rows))
    return [[tuple(v*(L//den) for v in dif[i]) for dif,den in rows] for i in range(r)]

def candidates(r):
    # A canonical candidate separator polynomial: augmented Boolean
    # Gamma in rank r-2. Isolate its roots, then certify an entire
    # rational neighborhood of each selected algebraic separator.
    t=sp.Symbol("t")
    p=gamma(B(r-2))
    q=sp.Poly.from_list([v*(-1)**i for i,v in reversed(list(enumerate(p)))],t)
    ints=q.intervals(eps=sp.Rational(1,10**43))
    assert len(ints)==q.degree() and all(m==1 and a>0 for (a,b),m in ints)
    den=10**40
    out=[]
    for (a,b),m in ints[:(r-1)//2-1]:
        lo=int(sp.floor(a*den)); hi=int(sp.ceiling(b*den))
        out.append((lo,hi,den))
    return out

def signed_eval(r,j,interval):
    l,h,b=interval; d=(r-1)//2
    lows=[]; highs=[]
    for i in range(d+1):
        x,y=l**i*b**(d-i),h**i*b**(d-i)
        if (i+j)%2: x,y=-y,-x
        lows.append(x); highs.append(y)
    def bounds(p):
        return (sum(v*(a if v>=0 else b) for v,a,b in zip(p,lows,highs)),
                sum(v*(b if v>=0 else a) for v,a,b in zip(p,lows,highs)))
    return bounds

for r in range(5,27):
    N=3*r
    tr=newton(r,N)
    nodes=candidates(r)
    misses=[]; actual=[]; tailbad=[]
    for j,box in enumerate(nodes,1):
        bound=signed_eval(r,j,box)
        for n in range(r+2,N):
            row=[vec(r,n,c) for c in range(r+1)]
            vs=[bound(p)[0] for p in row]
            if not fixed(r,n,vs):
                misses.append((n-r,j))
                # Test actual copaving matroids, not the packing relaxation:
                # uniform; one circuit; and all r-subsets of fixed sum mod n.
                # Coprime shifts give equally many sets of each sum.
                from math import gcd
                tests=[("uniform",row[0])]
                tests.extend((c,tuple(x+y for x,y in zip(row[0],row[c])))
                             for c in range(1,r+1))
                if gcd(r,n)==1:
                    m=C(n,r)//n
                    tests.append(("cyclic",tuple(x+m*y for x,y in zip(row[0],row[r]))))
                for label,p in tests:
                    if bound(p)[1]<=0: actual.append((n-r,j,label))
        for i,row in enumerate(tr):
            v=[bound(p)[0] for p in row]
            low=v[0]+sum(min(t,0) for t in v[1:])
            if low<0 or (not i and not low):
                tailbad.append(j);break
    print("r",r,"canonical algebraic gaps",len(nodes),
          "finite misses",len(misses),misses[:8],
          "tail misses",tailbad,"actual wrong signs",len(actual),actual[:5],flush=True)
    pack.cache_clear(); mdl.cache_clear()
```
