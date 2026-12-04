```python
from math import comb
from functools import cache
from collections import Counter

N = 12
zero = (0,)*N
P, D, T = (4,4,4), (2,4,4,4), (3,4,4,4)

@cache
def M(i,n):
    if i == 0:
        return 100 if n else 0
    s = 0
    for j in range(i,0,-1):
        if not n:
            break
        a = j
        while comb(a+1,j) <= n:
            a += 1
        n -= comb(a,j)
        s += comb(a+1,j+1)
    return s

@cache
def ci(ds):
    c = [1]
    for d in ds:
        c = [sum(c[max(0,k+1-d):k+1]) for k in range(len(c)+d-1)]
    return tuple(c)

@cache
def nxt(ds,k,a):
    c = ci(ds)
    j = len(c)-k-2
    if j < 0:
        return (0,)
    def ok(i,a,b):
        return b <= M(i,a)-int(i>=3 and a>0)
    return tuple(b for b in range(c[k+1]+1)
                 if ok(k,a,b) and ok(j,c[k+1]-b,c[k]-a))

def generate(ds,p=(1,),length=None):
    if len(p)==N:
        if length is None or sum(p)==length:
            yield p
        return
    for b in nxt(ds,len(p)-1,p[-1]):
        if length is None or sum(p)+b<=length<=sum(p)+b+sum(ci(ds)[len(p)+1:]):
            yield from generate(ds,p+(b,),length)

@cache
def pool(ds):
    return (zero,)+tuple(generate(ds))

@cache
def fits(h,ds):
    return h==zero or (h[0]==1 and all(v in nxt(ds,i,u)
                     for i,(u,v) in enumerate(zip(h,h[1:]))))

def le(h,g):
    return all(a<=b for a,b in zip(h,g))

def orders(h,a,b,X,Y):
    f=[]; r=[]
    for x in X:
        if h[:a]==x[:a]:
            y=tuple(m-n for m,n in zip(h[a:],x[a:]))+(0,)*a
            if min(y)>=0 and Y(y): f.append((x,y))
        if not any(x[-b:]):
            z=tuple(m-n for m,n in zip(h,(0,)*b+x[:-b]))
            if min(z)>=0 and Y(z): r.append((x,z))
    return [(x,y,w,z) for x,y in f for w,z in r if le(w,x) and le(y,z)]

ts=[t for t in generate(T,(1,4,10,19),101) if t[4]<=16]
raw={t:m for t in ts if (m:=orders(t,1,2,pool(P),lambda v:fits(v,D)))}
rows=[(t,x,y,w,z) for t,m in raw.items() for x,y,w,z in m]
print("raw paired assignments by target rank:",sorted(Counter(sum(t[:5]) for t,*_ in rows).items()),flush=True)
print("distinct labelled side profiles:",[len({r[i] for r in rows}) for i in range(1,5)],flush=True)

# Compare progressively stronger NECESSARY screens. Level 0: just the link;
# 1: also the link from the least new equation; 2: forced products at the
# least new degree; 3: forced products at every degree <= j.
@cache
def side(h,q,j,level):
    if h==zero: return True
    anchor=(2,) if q else ()
    dim=lambda k:(k+1)**2 if q else comb(k+2,2)
    if not fits(h,anchor+(j,4,4)): return False
    if not level: return True
    e=next((k for k in range(1,j) if h[k]<dim(k)),j)
    if not fits(h,anchor+(e,4,4)): return False
    if level==1: return True
    for d in ((e,) if level==2 else range(e,j+1)):
        for a in range(1,d//2+1):
            b=d-a
            if h[d]>dim(a)+dim(b)-2: continue
            if not orders(h,a,b,eligible(q,a,level),lambda v:side(v,q,b,level)):
                return False
    return True

@cache
def eligible(q,j,level):
    return tuple(v for v in pool(((2,) if q else ())+(j,4,4)) if side(v,q,j,level))

@cache
def split(h,level):
    if h==zero: return True
    ps=eligible(False,4,level)
    return bool(orders(h,1,1,ps,frozenset(ps).__contains__))

def tally(rows):
    return (len({r[0] for r in rows}),len(rows))

for plev in range(4):
    rr=[r for r in rows if side(r[1],False,4,plev) and side(r[3],False,4,plev)]
    print("ternary level",plev,"alone",tally(rr),flush=True)
    for name in ("irreducible","split"):
        cnt=[]
        for qlev in range(4):
            test=(lambda h:side(h,True,4,qlev)) if name=="irreducible" else (lambda h:split(h,qlev))
            ss=[r for r in rr if test(r[2]) and test(r[4])]
            cnt.append(tally(ss))
        print(name,"(target,assignment) counts for side levels 0..3:",cnt,flush=True)
```
