```python
from functools import cache
from itertools import product, combinations
from collections import Counter
from math import comb

@cache
def U(v,q):
    u=(1,)
    for d in (2,)*q+(3,)*(v-q):
        u=tuple(sum(u[max(0,i-d+1):i+1]) for i in range(len(u)+d-1))
    return u

@cache
def M(i,n):
    if not n or not i: return 5 if n else 0
    z=0
    for j in range(i,0,-1):
        if not n: break
        t=j
        while comb(t+1,j)<=n: t+=1
        n-=comb(t,j); z+=comb(t+1,j+1)
    return z-int(i>=2)

def tr(h):
    j=len(h)
    while j and h[j-1]==0: j-=1
    return tuple(h[:j])

def lk(h,u):
    assert len(h)<=len(u)
    return tuple(x-y for x,y in zip(u,(h+(0,)*(len(u)-len(h)))[::-1]))

def le(a,b): return len(a)<=len(b) and all(x<=y for x,y in zip(a,b))
def grow(h):
    return min(h,default=0)>=0 and (not h or h[0]==1) and all(y<=M(i,x) for i,(x,y) in enumerate(zip(h,h[1:])))

def L(h): return h[1] if len(h)>1 else 0
def Q(h): return h[2] if len(h)>2 else 0

@cache
def ht(e,n): return next(t for t in range(e+1) if comb(e-t+1,2)<=n)

def eff(h,v,q):
    e=L(h)
    return e,max(0,q-v+e,ht(e,Q(h)))

@cache
def fits(h,v,q):
    u=U(v,q)
    if len(h)>len(u) or any(x>y for x,y in zip(h,u)): return False
    for z in (h,tr(lk(h,u))):
        if not grow(z): return False
        if not z: continue
        ev=eff(z,v,q)
        if ev!=(v,q) and not fits(z,*ev): return False
    return True

@cache
def gs(v,q,s):
    u=U(v,q)
    if s>=len(u): return frozenset()
    if s<=1: return frozenset([(1,)*(s+1)])
    out=set()
    for mid in product(*(range(1,min(u[i],u[s-i])+1) for i in range(1,s//2+1))):
        a=(1,)+mid; h=a+(a[::-1] if s%2 else a[-2::-1])
        if not fits(h,v,q): continue
        ev=eff(h,v,q)
        if ev!=(v,q):
            if h in gs(*ev,s): out.add(h)
            continue
        for p in range(1,s):
            amb=(v-1,max(0,q-1)) if p==1 else (v,q)
            ys=[y for y in gs(v,q,s-p) if le(y,h) and fits(
                tr(tuple(a-b for a,b in zip(h,(0,)*p+y))),*amb)]
            if not ys: break
            for i in range(1,(s-p)//2+1):
                r=min(y[i] for y in ys)-1
                cod=comb(h[i]-r+1,2) if 2*i==s-p else (h[i]-r)*(h[s-p-i]-r)
                if cod<h[p]: break
            else:
                N=comb(v+1,2)-Q(h)
                if p==1 and q<2 and N>=2 and h not in gs(v,2,s) and min(L(y) for y in ys)>v-N: break
                continue
            break
        else: out.add(h)
    return frozenset(out)

@cache
def subok(x,f,q):
    return min(x)>=0 and fits(tr(x),5,q) and fits(tr(x),*eff(f,5,q))

def pair(h,f,g,q):
    o=tuple(a+b-c for a,b,c in zip(f,g,h))
    return (subok(tuple(a-b for a,b in zip(h,f))[::-1],g,q)
            and subok(tuple(a-b for a,b in zip(h,g))[::-1],f,q)
            and subok(o,f,q) and subok(o,g,q))

@cache
def predicates(h,q):
    s=len(h)-1
    if not fits(tr(h),5,q): return ()
    pool=sorted(g for g in gs(5,q,s) if le(g,h))
    ans=[]
    for f in pool:
        if not pair(h,f,f,q): continue
        ranks=[i for i in range(1,s//2+1) if h[i]==h[s-i]==f[i]]
        sp=[g for g in pool if le(g,f) and g!=f and pair(h,f,g,q)] if ranks else []
        drop=all(any(g[i]<f[i] for g in sp) for i in ranks)
        centroid=not(s>=4 and s>2*(L(f)//2) and h[s-1]==L(f))
        ans.append((f,drop,centroid))
    return tuple(ans)

def bounded(bounds,budget):
    if not bounds:
        yield (); return
    for n in range(min(bounds[0],budget)+1):
        for rest in bounded(bounds[1:],budget-n): yield (n,)+rest

for q in (1,0):
    box=list(product(*(range(d) for d in (2,)*q+(3,)*(5-q))))
    cub=[m for m in box if sum(m)==3]
    mult={m:{v for v in box if le(m,v)} for m in cub}
    cs=Counter()
    for a,b in combinations(cub,2):
        N=Counter(sum(v) for v in mult[a]|mult[b])
        cs[tuple(N[10-q-i] for i in range(8-q))]+=1
    for h in cs:
        assert any(drop and cent for f,drop,cent in predicates(h,q))
    print("q; checked actual monomial pencils, distinct; minimum actual length and one row:",
          q,sum(cs.values()),len(cs),min(map(sum,cs)),min(cs,key=sum),flush=True)

q=1; s=6; maxlen=46
allrows=set()
for f in gs(5,1,s):
    budget=maxlen-sum(f)-1
    if budget<0: continue
    for mid in bounded(f[1:-1],budget):
        h=tuple(x+y for x,y in zip(f,(0,)+mid+(1,)))
        allrows.add(h)
print("mixed: unrestricted length cutoff, distinct enumerated terminal rows:",maxlen,len(allrows),flush=True)
rows=[set() for _ in range(4)]
examples={}
for h in sorted(allrows):
    for f,drop,cent in predicates(h,1):
        for j,test in enumerate((True,drop,cent,drop and cent)):
            if test:
                rows[j].add(h)
                if (j,sum(h)) not in examples: examples[j,sum(h)]=(f,h)
for j,T in enumerate(rows):
    print(("two general orders","plus rank drop","plus centroid only","plus both")[j],
          "counts by total length:",sorted(Counter(map(sum,T)).items()))
    if T: print("minimum chain:",examples[j,min(map(sum,T))])
surv=sorted(h for h in rows[-1] if sum(h)<=44)
print("unrestricted mixed surviving rows of length <=44:",len(surv),surv[:18])
```
