```python
from math import comb
from functools import cache
from collections import Counter
from itertools import accumulate

N = 12

@cache
def mac(i,v):
    if i == 0:
        return 100 if v else 0
    z = 0
    for j in range(i,0,-1):
        if not v:
            break
        n = j
        while comb(n+1,j) <= v:
            n += 1
        v -= comb(n,j)
        z += comb(n+1,j+1)
    return z

@cache
def ci(ds):
    c = [1]
    for d in ds:
        c = [sum(c[max(0,k-d+1):k+1]) for k in range(len(c)+d-1)]
    return tuple(c)

@cache
def nxt(ds,k,a):
    h = ci(ds)
    s = len(h)-1
    if k>=s:
        return (0,)
    j = s-k-1
    return tuple(b for b in range(h[k+1]+1)
                 if b <= mac(k,a)-(k>=3 and a>0)
                 and h[k]-a <= mac(j,h[k+1]-b)-(j>=3 and b<h[k+1]))

@cache
def fits(h,ds):
    return h[0]==1 and all(b in nxt(ds,k,a) for k,(a,b) in enumerate(zip(h,h[1:])))

def gen(ds,h=(1,),length=None):
    if len(h)==N:
        if length is None or sum(h)==length:
            yield h
        return
    for b in nxt(ds,len(h)-1,h[-1]):
        if length is None or sum(h)+b<=length<=sum(h)+b+sum(ci(ds)[len(h)+1:]):
            yield from gen(ds,h+(b,),length)

P=(4,4,4)
D=(2,4,4,4)
T=(3,4,4,4)
ps=list(gen(P))
ts=[t for t in gen(T,(1,4,10,19),101) if t[4]<=16]
print("raw ternary/target counts",len(ps),len(ts),flush=True)

# Exact sequence for a factorization fg in the Artinian ideal.
# Given the trace of f, recover the colon by f; alternatively given the
# colon by g, recover the trace of g. All tuples include terminal zeroes.
def colon(h,x,deg):
    if h[:deg]!=x[:deg]:
        return None
    y=tuple(a-b for a,b in zip(h[deg:],x[deg:]))+(0,)*deg
    return y if min(y)>=0 else None

def trace(h,w,deg):
    if any(w[-deg:]):
        return None
    z=tuple(a-b for a,b in zip(h,(0,)*deg+w[:-deg]))
    return z if min(z)>=0 else None

def le(x,y):
    return all(a<=b for a,b in zip(x,y))

@cache
def small(ds):
    return tuple(gen(ds))

# In the ambient P^2 polynomial ring or the coordinate ring of an
# irreducible quadric surface in P^3, product loci have the sum of the
# projective dimensions of the factors (finite fibers by divisors).
# For every forced binary factorization, use BOTH trace-colon orders.
@cache
def screen(h,quad,j):
    anchor=(2,) if quad else ()
    if not fits(h,anchor+(j,4,4)):
        return False
    def dim(k):
        return (k+1)**2 if quad else comb(k+2,2)
    for k in range(1,j):
        if h[k]<dim(k) and not screen(h,quad,k):
            return False
    for a in range(1,j//2+1):
        b=j-a
        if h[j]>dim(a)+dim(b)-2:
            continue
        fw=[]
        rv=[]
        for x in small(anchor+(a,4,4)):
            if not screen(x,quad,a):
                continue
            y=colon(h,x,a)
            if y is not None and screen(y,quad,b):
                fw.append((x,y))
            z=trace(h,x,b)
            if z is not None and screen(z,quad,b):
                rv.append((x,z))
        if not any(le(w,x) and le(y,z) for x,y in fw for w,z in rv):
            return False
    return True

ps1=[p for p in ps if screen(p,False,4)]
print("refined ternary count",len(ps1),flush=True)
for refine in (False,True):
    cnt=Counter()
    first={}
    for t in ts:
        f=[]
        r=[]
        for p in (ps1 if refine else ps):
            b=colon(t,p,1)
            if b is not None and (screen(b,True,4) if refine else fits(b,D)):
                f.append((p,b))
            e=trace(t,p,2)
            if e is not None and (screen(e,True,4) if refine else fits(e,D)):
                r.append((p,e))
        match=next(((x,y,w,z) for x,y in f for w,z in r if le(w,x) and le(y,z)),None)
        if match:
            rk=sum(t[:5])
            cnt[rk]+=1
            first.setdefault(rk,(t,match))
    print("forced product screens:",refine,"full target counts",sorted(cnt.items()),
          "first witness by rank",first,flush=True)
```
