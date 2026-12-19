```python
from math import comb
from functools import cache
from collections import Counter

N=12
Z=(0,)*N
@cache
def mac(i,v):
    if i==0:
        return 100 if v else 0
    z=0
    for j in range(i,0,-1):
        if not v: break
        n=j
        while comb(n+1,j)<=v: n+=1
        v-=comb(n,j)
        z+=comb(n+1,j+1)
    return z

@cache
def ci(ds):
    c=[1]
    for d in ds:
        c=[sum(c[max(0,k+1-d):k+1]) for k in range(len(c)+d-1)]
    return tuple(c)

@cache
def nxt(ds,k,a):
    h=ci(ds)
    s=len(h)-1
    if k>=s: return (0,)
    j=s-k-1
    return tuple(b for b in range(h[k+1]+1)
                 if b<=mac(k,a)-int(k>=3 and a>0)
                 and h[k]-a<=mac(j,h[k+1]-b)-int(j>=3 and b<h[k+1]))

@cache
def fits(h,ds):
    return h==Z or (h[0]==1 and all(b in nxt(ds,k,a)
                       for k,(a,b) in enumerate(zip(h,h[1:]))))

def gen(ds,h=(1,),length=None):
    if len(h)==N:
        if length is None or sum(h)==length: yield h
        return
    for b in nxt(ds,len(h)-1,h[-1]):
        if length is None or sum(h)+b<=length<=sum(h)+b+sum(ci(ds)[len(h)+1:]):
            yield from gen(ds,h+(b,),length)

@cache
def pool(ds): return (Z,)+tuple(gen(ds))

def colon(h,x,a):
    if h[:a]!=x[:a]: return None
    y=tuple(m-n for m,n in zip(h[a:],x[a:]))+(0,)*a
    return y if min(y)>=0 else None

def trace(h,w,b):
    if any(w[-b:]): return None
    z=tuple(m-n for m,n in zip(h,(0,)*b+w[:-b]))
    return z if min(z)>=0 else None

def le(x,y): return all(m<=n for m,n in zip(x,y))

def ordered(h,a,b,left,right):
    f=[]; r=[]
    for x in left:
        y=colon(h,x,a)
        if y is not None and right(y): f.append((x,y))
        z=trace(h,x,b)
        if z is not None and right(z): r.append((x,z))
    return f,r

def match(f,r):
    return next(((x,y,w,z) for x,y in f for w,z in r if le(w,x) and le(y,z)),None)

# Correct for a possible factor already belonging to the ideal:
# its colon is the unit ideal, with identically zero quotient profile.
@cache
def screen(h,q,j):
    if h==Z: return True
    anchor=(2,) if q else ()
    if not fits(h,anchor+(j,4,4)): return False
    def dim(k): return (k+1)**2 if q else comb(k+2,2)
    if any(h[k]<dim(k) and not screen(h,q,k) for k in range(1,j)): return False
    for a in range(1,j//2+1):
        b=j-a
        if h[j]>dim(a)+dim(b)-2: continue
        f,r=ordered(h,a,b,eligible(q,a),lambda v:screen(v,q,b))
        if not match(f,r): return False
    return True

@cache
def eligible(q,a):
    ds=((2,) if q else ())+(a,4,4)
    return tuple(x for x in pool(ds) if screen(x,q,a))

P=(4,4,4); B=(2,4,4,4); T=(3,4,4,4)
ps=eligible(False,4)
pset=frozenset(ps)

@cache
def quad_split(h):
    if h==Z: return True
    if not fits(h,B): return False
    f,r=ordered(h,1,1,ps,pset.__contains__)
    return bool(match(f,r))

ts=[t for t in gen(T,(1,4,10,19),101) if t[4]<=16]
print("ternary profiles, excluding zero:",len(ps)-1,flush=True)
for name,test in (("irreducible",lambda v:screen(v,True,4)),("split",quad_split)):
    cnt=Counter(); ex={}
    for t in ts:
        f,r=ordered(t,1,2,ps,test)
        m=match(f,r)
        if m:
            rank=sum(t[:5]); cnt[rank]+=1; ex.setdefault(rank,(t,m))
    print("quadric:",name,"surviving target counts:",sorted(cnt.items()),
          "first by rank:",ex,flush=True)
```
