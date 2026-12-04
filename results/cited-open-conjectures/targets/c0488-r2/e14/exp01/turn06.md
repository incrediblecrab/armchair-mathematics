```python
from math import comb
from functools import cache
from collections import Counter

N=12
Z=(0,)*N
P,D,T=(4,4,4),(2,4,4,4),(3,4,4,4)

@cache
def ci(ds):
    c=[1]
    for d in ds:
        c=[sum(c[max(0,k+1-d):k+1]) for k in range(len(c)+d-1)]
    return tuple(c)

@cache
def M(i,n):
    if i==0: return 100 if n else 0
    v=0
    for j in range(i,0,-1):
        if not n: break
        k=j
        while comb(k+1,j)<=n: k+=1
        n-=comb(k,j)
        v+=comb(k+1,j+1)
    return v

def ok(i,a,b):
    return b<=M(i,a)-int(i>=3 and a>0)

@cache
def nxt(ds,k,a):
    c=ci(ds)
    j=len(c)-2-k
    if j<0: return (0,)
    return tuple(b for b in range(c[k+1]+1)
                 if ok(k,a,b) and ok(j,c[k+1]-b,c[k]-a))

def gen(ds,h=(1,),length=None):
    if len(h)==N:
        if length is None or sum(h)==length: yield h
        return
    for b in nxt(ds,len(h)-1,h[-1]):
        if length is None or sum(h)+b<=length<=sum(h)+b+sum(ci(ds)[len(h)+1:]):
            yield from gen(ds,h+(b,),length)

@cache
def pool(ds): return (Z,)+tuple(gen(ds))

@cache
def fits(h,ds):
    return h==Z or (h[0]==1 and all(b in nxt(ds,k,a)
                       for k,(a,b) in enumerate(zip(h,h[1:]))))

def orders(h,a,b,left,right):
    f=[]; r=[]
    for x in left:
        if h[:a]==x[:a]:
            y=tuple(m-n for m,n in zip(h[a:],x[a:]))+(0,)*a
            if min(y)>=0 and right(y): f.append((x,y))
        if not any(x[-b:]):
            z=tuple(m-n for m,n in zip(h,(0,)*b+x[:-b]))
            if min(z)>=0 and right(z): r.append((x,z))
    return [(x,y,w,z) for x,y in f for w,z in r
            if all(a<=b for a,b in zip(w,x)) and all(a<=b for a,b in zip(y,z))]

def least(h,quad=False):
    return next((k for k in range(1,4)
                 if h[k]<((k+1)**2 if quad else comb(k+2,2))),4)

def short(h):
    return tuple(h[:max((i+1 for i,x in enumerate(h) if x),default=0)])

def linkcheck(h,ds):
    c=ci(ds)
    if any(h[len(c):]): return ("beyond socle",len(c))
    for k,v in enumerate(c):
        if h[k]>v: return ("CI cap",k,h[k],v)
    dual=tuple(v-a for v,a in zip(reversed(c),reversed(h[:len(c)])))
    for k,(a,b) in enumerate(zip(dual,dual[1:])):
        if not ok(k,a,b): return ("residual growth",k,a,b,M(k,a)-int(k>=3 and a>0))
    return "pass"

ps=pool(P)
pl=[x for x in ps if fits(x,(least(x),4,4))]
targets=[t for t in gen(T,(1,4,10,19),101) if t[4]<=16]
rows=[]
for t in targets:
    rows.extend((t,*m) for m in orders(t,1,2,pl,lambda y:fits(y,D)))
print("shortened ternary link: assignments by rank:",Counter(sum(r[0][:5]) for r in rows))
pbad=Counter()
for t,x,y,w,z in rows:
    details=[]
    for h in (x,w):
        e=least(h)
        # Numerical codimension criterion for a forced product at least degree.
        for a in range(1,e//2+1):
            b=e-a
            if h[e]>comb(a+2,2)+comb(b+2,2)-2: continue
            # Deliberately use only the CI links of the two factors, with
            # no recursive product assumption, and include the unit ideal.
            count=len(orders(h,a,b,pool((a,4,4)),lambda v:fits(v,(b,4,4))))
            if not count:
                pbad[short(h),e,a,b]+=1
                details.append((short(h),e,a,b))
    print("target",short(t),"ternary sizes",sum(x),sum(w),
          "quadric failures",[linkcheck(h,(2,least(h,True),4,4)) for h in (y,z)],
          "simple product failures",details)
print("distinct simple product obstructions and multiplicities:",list(pbad.items()))
```

