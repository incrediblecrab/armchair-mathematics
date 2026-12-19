```python
from math import comb
from functools import cache
from collections import Counter, deque

N = 9
O = (0,)*N
def pad(h): return tuple(h)+(0,)*(N-len(h))
@cache
def ci(t):
    h = [1]
    for d in t:
        h = [sum(h[max(0,i-d+1):i+1]) for i in range(len(h)+d-1)]
    return tuple(h)
@cache
def mac(x,i):
    v = 0
    for j in range(i,0,-1):
        if not x: break
        k = j
        while comb(k+1,j)<=x: k+=1
        x-=comb(k,j); v+=comb(k+1,j+1)
    return v
def le(a,b): return all(x<=y for x,y in zip(a,b))
@cache
def plain(h,t):
    return min(h)>=0 and le(h,pad(ci(t))) and (h==O or (h[0]==1 and all(
        h[i+1]<=mac(h[i],i)-int(i>=2 and h[i]>0) for i in range(1,N-1))))
@cache
def link(h,t):
    H=ci(t)
    return pad([H[i]-h[len(H)-1-i] for i in range(len(H))])
@cache
def audit(h,t,cap):
    # Breadth-first certificate: the first impossible quotient or link.
    todo=deque([(h,t,0)]); seen=set()
    while todo:
        v,s,depth=todo.popleft()
        if (v,s) in seen: continue
        seen.add((v,s))
        if not plain(v,s): return (v,s,depth)
        if v==O: continue
        todo.append((link(v,s),s,depth+1))
        if cap<0: continue
        e=v[1]; q=comb(e+1,2)-v[2]
        maxdim=max(i for i in range(e+1) if comb(i+1,2)<=v[2])
        r=max(e-maxdim, int(q>0), 2*int(q>e))
        for i in range(min(r,cap)+1):
            todo.append((v,(2,)*i+(3,)*(e-i),depth+1))
    return None

def gen(t,p=(1,),length=None):
    if length is not None and not sum(p)<=length<=sum(p)+sum(ci(t)[len(p):]):
        return
    if len(p)==len(ci(t)):
        h=pad(p)
        if plain(h,t) and plain(link(h,t),t): yield h
        return
    i=len(p)-1; top=ci(t)[i+1]
    if i: top=min(top,mac(p[i],i)-int(i>=2 and p[i]>0))
    for n in range(top+1): yield from gen(t,p+(n,),length)
def diff(h,g,k):
    return tuple(h[i]-(g[i-k] if i>=k else 0) for i in range(N))
def unshift(h,b):
    if h[0]!=b[0] or not le(b,h): return None
    return pad([x-y for x,y in zip(h[1:],b[1:])])

H=(3,3,3,3); K=(2,3,3,3); T=(3,3,3)
AA=[a for a in gen(H,(1,4,10),35) if sum(a[:5])<=30 and sum(a[6:])<=1]
TT=list(gen(T))+[O]

for cap in (-1,0,1,2,4):
    ts=[b for b in TT if audit(b,T,cap) is None]
    counts=Counter(); table=[]
    for a in AA:
        if audit(a,H,cap) is not None: continue
        bs=[]; gs=[]
        for b in ts:
            c=unshift(a,b)
            if c is not None and le(c,a) and audit(c,K,cap) is None:
                bs.append((b,c))
        for g in ts:
            e=diff(a,g,2)
            if min(e)>=0 and audit(e,K,cap) is None:
                gs.append((g,e))
        by_order=sum(le(g,b) for b,c in bs for g,e in gs)
        both=sum(le(g,b) and le(c,e) for b,c in bs for g,e in gs)
        counts.update(A=1,forward=len(bs),reverse=len(gs),cartesian=len(bs)*len(gs),
                      g_le_b=by_order,both=both)
        table.append((a[3:7],len(bs),len(gs),by_order,both))
    print("forced quadrics cap",cap,dict(counts))
    if cap==4: print("columns (a3..a6), forward, reverse, g<=b, plus c<=e:",table)

# Is the forward order, or even the geometric upper bound on the tail
# in degree >=6, needed if we test A/QA and A/(0:Q) first?
for tail in (1,35):
    all_a=[a for a in gen(H,(1,4,10),35) if sum(a[:5])<=30 and sum(a[6:])<=tail]
    ts=[g for g in TT if audit(g,T,4) is None]
    for check_A in (False,True):
        hist=Counter()
        for a in all_a:
            if check_A and audit(a,H,4) is not None: continue
            for g in ts:
                if g[0]!=1: continue  # Q nonzero in A since I_2=0
                e=diff(a,g,2)
                if min(e)<0 or not le(g,a) or not plain(e,K): continue
                cert=audit(e,K,4)
                hist["survive" if cert is None else ("failure at depth",cert[2])]+=1
        print("reverse only, tail cap",tail,"check A",check_A,dict(hist))
```
