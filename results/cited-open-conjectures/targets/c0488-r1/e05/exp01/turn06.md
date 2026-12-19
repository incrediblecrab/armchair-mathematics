```python
from math import comb
from functools import cache
from collections import Counter

N = 9
O = (0,)*N
T, K, H = (3,3,3), (2,3,3,3), (3,3,3,3)
def pad(v): return tuple(v)+(0,)*(N-len(v))
@cache
def ci(t):
    p = (1,)
    for d in t:
        p = tuple(sum(p[max(0,i-d+1):i+1]) for i in range(len(p)+d-1))
    return p
@cache
def mac(v,i):
    a=0
    for j in range(i,0,-1):
        if not v: break
        k=j
        while comb(k+1,j)<=v: k+=1
        v-=comb(k,j); a+=comb(k+1,j+1)
    return a
def le(a,b): return all(x<=y for x,y in zip(a,b))
@cache
def plain(h,t):
    return min(h)>=0 and le(h,pad(ci(t))) and (h==O or (h[0]==1 and all(
        h[i+1]<=mac(h[i],i)-int(i>=2 and h[i]>0) for i in range(1,N-1))))
@cache
def link(h,t):
    u=ci(t)
    return pad([u[i]-h[len(u)-1-i] for i in range(len(u))])
@cache
def children(h,t):
    if h==O: return ()
    e=h[1]
    # Only use one quadric if there is one after eliminating linear forms.
    ts=[(3,)*e]
    if h[2]<comb(e+1,2): ts.append((2,)+(3,)*(e-1))
    return ((link(h,t),t),)+tuple((h,s) for s in ts if s!=t)
@cache
def ok(h,t,depth):
    if not plain(h,t): return False
    if depth==0: return True
    if depth>0: return all(ok(v,s,depth-1) for v,s in children(h,t))
    todo=[(h,t)]; seen=set()
    while todo:
        v,s=todo.pop()
        if (v,s) not in seen:
            if not plain(v,s): return False
            seen.add((v,s)); todo.extend(children(v,s))
    return True
def generate(t,p=(1,),length=None):
    u=ci(t)
    if length is not None and not sum(p)<=length<=sum(p)+sum(u[len(p):]): return
    if len(p)==len(u):
        h=pad(p)
        if ok(h,t,1): yield h
        return
    i=len(p)-1; top=u[i+1]
    if i: top=min(top,mac(p[i],i)-int(i>=2 and p[i]>0))
    for j in range(top+1): yield from generate(t,p+(j,),length)
def shift(h,k): return (0,)*k+h[:-k]
def subtract(h,p): return tuple(x-y for x,y in zip(h,p))
allA=[a for a in generate(H,length=35) if sum(a[:5])<=30]
allT=list(generate(T))+[O]
print("Raw A vectors by (embedding dimension,a2):",
      sorted(Counter(a[1:3] for a in allA).items()))
print("No-quadrics profiles with a3>10:",[a for a in allA if a[2]==10 and a[3]>10])

def run(depth):
    ts=[b for b in allT if ok(b,T,depth)]
    counts={s:Counter() for s in ("original","no tail bound","unrestricted")}
    live=[]
    for a in allA:
        if not ok(a,H,depth): continue
        bs=[]; gs=[]
        for b in ts:
            v=subtract(a,b)
            if v[0]==0 and min(v)>=0:
                c=pad(v[1:])
                if le(c,a) and ok(c,K,depth): bs.append((b,c))
            e=subtract(a,shift(b,2))
            if min(e)>=0 and ok(e,K,depth): gs.append((b,e))
        order=[(b,c,g,e) for b,c in bs for g,e in gs if le(g,b)]
        both=[x for x in order if le(x[1],x[3])]
        live.extend((a,)+x for x in both)
        tags=["unrestricted"]
        if a[2]==10:
            tags.append("no tail bound")
            if sum(a[6:])<=1: tags.append("original")
        for s in tags:
            counts[s].update(A=1,quadric_free=int(a[2]==10),a3_gt10=int(a[3]>10),
                             forward=len(bs),reverse=len(gs),g_le_b=len(order),both=len(both))
    print("depth",depth, {k:dict(v) for k,v in counts.items()})
    if live and depth==-1:
        print("surviving A vectors:",sorted(set(x[0] for x in live)))
        print("first witnesses:",live[:3])
    return live
for d in (1,2,3,4,5,-1): run(d)
```
