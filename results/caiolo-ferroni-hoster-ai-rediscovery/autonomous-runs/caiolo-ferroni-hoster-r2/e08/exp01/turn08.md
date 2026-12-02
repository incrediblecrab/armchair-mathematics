```python
from functools import cache
from itertools import groupby
from math import comb
from fractions import Fraction
from collections import Counter
from time import monotonic

# Stress the same relaxation where root crowding is more plausible: high
# rank, many one-dimensional branches, a nearly full-dimensional W, and
# field orders far beyond the finite histogram grid.
@cache
def gaussian(q,n,k):
    if k==0 or k==n: return 1
    return gaussian(q,n-1,k-1)+q**k*gaussian(q,n-1,k)

@cache
def edge(e,last=False):
    n=e-int(last)
    return tuple((-1)**(e+1+j)*comb(n-j,j) for j in range(n//2+1))

def add(f,g,c=1,i=0):
    for j,z in enumerate(g): f[i+j]+=c*z

def muladd(f,g,h,c=1):
    for i,z in enumerate(g): add(f,h,c*z,i)

@cache
def projections(q,b):
    if not b: return (((),0,1),)
    out=Counter()
    for v,_,count in projections(q,b[:-1]):
        for k in range(b[-1]+1):
            u=tuple(sorted(v+(k,))) if k else v
            out[u]+=count*gaussian(q,b[-1],k)
    return tuple((v,sum(b)-sum(v),n) for v,n in out.items())

@cache
def wfactor(q,D,h,Y):
    return gaussian(q,D,h)*q**(h*Y)

@cache
def B(q,D,b):
    r=D+sum(b)
    ans=list(edge(r,True)); groups={}
    for v,Y,z in projections(q,b):
        for h in range(D+1):
            e=D-h+Y
            if not 0<e<r: continue
            if e not in groups: groups[e]=[0]*((r-e-1)//2+1)
            add(groups[e],B(q,h,v),z*wfactor(q,D,h,Y))
    for e,g in groups.items(): muladd(ans,edge(e),g)
    return tuple(ans)

@cache
def C(q,D,b):
    ans=list(B(q,D,b))
    for u in range(1,D+1): muladd(ans,edge(u),B(q,D-u,b),-gaussian(q,D,u))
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

def evaluated(f,n,d):
    v=f[-1]
    if d==1:
        for x in f[-2::-1]: v=x-n*v
    else:
        p=1
        for x in f[-2::-1]:
            p*=d
            v=p*x-n*v
    return v

def bound2(f):
    m=len(f)-1; last=abs(f[-1]).bit_length()
    return 2+max((abs(x).bit_length()+1-last+m-k-1)//(m-k)
                 for k,x in enumerate(f[:-1]) if x)

def certify(fs):
    if any(min(f[0],f[-1])<=0 for f in fs): return None,"boundary"
    m=len(fs[0])-1
    lo=-max(bound2(f[::-1]) for f in fs)
    hi=max(bound2(f) for f in fs)
    for res in (2,8,32,128):
        sep=[]
        for e in range(lo,hi+1):
            for i in range(res):
                t=Fraction((res+i)<<max(e,0), res<<max(-e,0))
                j=len(sep)+1
                if all((-1)**j*evaluated(f,t.numerator,t.denominator)>0 for f in fs):
                    sep.append(t)
                    if len(sep)==m-1: return tuple(sep),res
    return None,("mesh",lo,hi)

def patterns(r):
    n=r-3
    yield "many singles",3,(1,)*n
    yield "long branch",3,(1,n-1)
    yield "two short branches",3,(1,1,n-2)
    yield "large W, pair",r-2,(1,1)
    yield "large W, five singles",r-5,(1,)*5
    yield "large W, unequal pair",r-5,(2,3)
    if r<=40:
        yield "singles and a three",3,(1,)*(n-3)+(3,)
        yield "balanced pair",3,(n//2,n-n//2)

started=monotonic()
tot=Counter(); failures=[]; stop=False
for q in (2,16,256,65536):
    for r in (20,28,40,56,72):
        certs=[]; tight=None
        for name,D,b in patterns(r):
            if monotonic()-started>242:
                stop=True; break
            fs=corners(q,D,b)
            sep,how=certify(fs)
            if sep is None:
                failures.append((q,r,name,D,b,how))
                print("uncertified:",failures[-1],flush=True)
            else:
                certs.append((name,how)); tot[q]+=1
                # A dimensionless exact sign margin; not comparable to the
                # denominator-cleared objective values in the histogram test.
                for j,t in enumerate(sep,1):
                    for h,f in enumerate(fs):
                        z=Fraction((-1)**j*evaluated(f,t.numerator,t.denominator),
                                   evaluated(tuple(abs(v) for v in f),
                                             -t.numerator,t.denominator))
                        if tight is None or z<tight[0]: tight=(z,name,j,h,t)
        if certs:
            z,name,j,h,t=tight
            k=0
            while z*(1<<k)<1: k+=1
            print("q,r, passed profiles and mesh resolutions:",q,r,certs,
                  "least normalized margin >= 2^-k:",k,"at",name,j,h,t,flush=True)
        if stop: break
    B.cache_clear(); C.cache_clear(); projections.cache_clear(); wfactor.cache_clear()
    if stop: break
print("certified counts by q:",dict(tot),"uncertified:",failures,
      "budget stop:",stop,flush=True)
```
