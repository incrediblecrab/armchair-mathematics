```python
from itertools import combinations
from functools import cache
from collections import Counter
from math import comb

# Locate the smallest gap among saturated hosts without universal vertices,
# as a positive control for the same search. Retain all gaps <= 4.
shapes = {(), (1,1), (1,1,2), (1,1,1,1), (1,1,2,2)}
def valid(ds):
    return tuple(sorted(x for x in ds if x)) in shapes

states = set()
for ds in shapes:
    for c in range(4):
        for j in range(min(c,len(ds))+1):
            for I in combinations(range(len(ds)),j):
                states.add(((0,)*(c-j)+tuple(ds[i] for i in I),
                            tuple(v for i,v in enumerate(ds) if i not in I)))
states = sorted(states)
ix = {x:i for i,x in enumerate(states)}
def compatible(X,Y):
    a,p = X
    b,q = Y
    return valid(p+q+tuple(v+len(b) for v in a)+tuple(v+len(a) for v in b))
raw = [tuple(i for i,X in enumerate(states) if compatible(X,Y)) for Y in states]
tests = sorted(set(raw))
match = [tests.index(raw[ix[(),(1,)*(2*j)]]) for j in range(3)]

@cache
def moves(i,b,ex):
    old,p = states[i]
    out = []
    cap = min(abs(b), (3 if ex==1 else 2) if b<0 else 3)
    for c in range(cap+1):
        a = [v+c for v in old]
        d = [len(old)+(c-1 if b<0 else 0)]*c
        if ex==2 and c and old:
            assert len(set(old))==1
            a[0] -= 1
            d[0] -= 1
        if ex==1 and c>=2:
            d[0] -= 1
            d[1] -= 1
        q = tuple(sorted(p+tuple(v for v in a if v)))
        if valid(tuple(d)+q):
            out.append((ix[tuple(sorted(d)),q],c))
    return out

@cache
def step(D,b,ex=0):
    out={}
    for i,w in D:
        for j,c in moves(i,b,ex):
            out[j]=max(out.get(j,-1),w+c)
    return tuple(sorted(out.items()))

@cache
def values(D):
    W=dict(D)
    return tuple(max(W.get(i,-1) for i in M) for M in tests)

@cache
def finish(V,h):
    return h+max(j+V[match[j]] for j in range(min(h,2)+1))

alphabet=(1,2,-2,3,-3,-4)
def inc(t,d,b):
    nd=max(0,(b if b>0 else 1)-d)
    return t+abs(b)-nd,nd
def edges(a,b):
    return a*abs(b)+(comb(-b,2) if b<0 else 0)

# t^2-12 <= 2e <= 18t implies t<=18 for gap<=4.
@cache
def future(t,d,prev,u4):
    v=12-t*t+int(t==0)
    for b in alphabet:
        if u4 and b==-4: continue
        nt,nd=inc(t,d,b)
        if nt<=18:
            v=max(v,2*edges(prev,b)+future(nt,nd,abs(b),u4 or b==-4))
    return v

stops=Counter()
sat=Counter()
best={}
visited=0
def search(w,N,E,t,d,u4,D,defects):
    global visited
    visited+=1
    V=values(D)
    if w:
        for h in range(19-t):
            n=N+2*h
            r=finish(V,h)
            s=r-3
            m=n-s
            if s<4 or m<5 or m%2!=1: continue
            gap=comb(m,2)-(m+3)//2-E-h
            if gap>4: continue
            label='strict' if gap<0 else str(gap)
            stops[label]+=1
            if h and 2+finish(V,h-1)!=r+1: continue
            if any(finish(values(X),h)!=r+1 for X in defects): continue
            iso=(len(w)==1 and w[0]>0)
            sat[label,iso]+=1
            data=(gap,n,s,m,w,h,r,E+h)
            if iso not in best or data<best[iso]: best[iso]=data
    prev=abs(w[-1]) if w else 0
    for b in alphabet:
        if u4 and b==-4: continue
        nt,nd=inc(t,d,b)
        if nt>18: continue
        ne=E+edges(prev,b)
        uu=u4 or b==-4
        if 2*ne+future(nt,nd,abs(b),uu)<0: continue
        U=step(D,b)
        ys={step(X,b) for X in defects}
        if w: ys.add(step(D,b,2))
        if b<0: ys.add(step(D,b,1))
        if any(all(x<=y for x,y in zip(values(Y),values(U))) for Y in ys):
            continue
        search(w+(b,),N+abs(b),ne,nt,nd,uu,U,ys)
search((),0,0,0,0,False,((ix[(),()],0),),())
print("complete; prefixes",visited,"stops",stops,"saturated (gap,has isolates)",sat)
print("minimum (gap,n,s,m,word,h,R,eF) by has isolates:",best)

# Cross-check the positive controls directly from the original join in G:
# count (center vertex set, undirected path) without requiring induced copies.
for iso,(gap,n,s,m,w,h,r,ef) in sorted(best.items()):
    F=set()
    prev=[]
    n0=0
    for b in w:
        bag=list(range(n0,n0+abs(b)))
        n0+=abs(b)
        F.update((i,j) for i in prev for j in bag)
        if b<0: F.update(combinations(bag,2))
        prev=bag
    F.update((n0+2*j,n0+2*j+1) for j in range(h))
    assert len(F)==ef and n==n0+2*h
    def copies(extra):
        V=range(n)
        adj=[set() for _ in V]
        for i,j in combinations(V,2):
            if (i,j) not in F or (i,j)==extra:
                adj[i].add(j)
                adj[j].add(i)
        count=0
        for C in combinations(V,s):
            if any(j not in adj[i] for i,j in combinations(C,2)): continue
            tail=set.intersection(*(adj[i] for i in C))
            for a in tail:
                for b in adj[a]&tail:
                    for c in (adj[b]&tail)-{a}:
                        count+=sum(d>a and d!=b for d in adj[c]&tail)
        return count
    base=copies(None)
    hist=Counter(copies(e) for e in F)
    assert base==0 and 0 not in hist
    print("has isolates",iso,"F edges",sorted(F),"eG",comb(n,2)-ef,
          "conjectured",comb(s,2)+s*m+(m+3)//2,
          "base copies",base,"added-edge copy-count histogram",dict(sorted(hist.items())))
```
