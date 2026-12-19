```python
from itertools import combinations, combinations_with_replacement, product
from functools import reduce, lru_cache
from operator import or_, and_
from collections import Counter
import time, random

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def add(A,m):
    return tuple(x|((m>>i&1)<<len(A)) for i,x in enumerate(A))+(m,)

def p6(A):
    def go(v,u,f,d):
        nxt=A[v]&~(u|f)
        if d==5:return bool(nxt)
        return any(go(w,u|1<<w,f|A[v],d+1) for w in bits(nxt))
    return any(go(v,1<<v,0,1) for v in range(len(A)))

def arm(h,m):
    return any(m>>i&1 and not (m>>((i+1)%h)&1 or m>>((i+2)%h)&1) for i in range(h))

def cores(h):
    H=(1<<h)-1
    base=add(add(tuple(1<<((i-1)%h)|1<<((i+1)%h) for i in range(h)),0),1<<h)
    masks=[m for m in range(1,H) if arm(h,m) and not p6(add(base,m|3<<h))]
    perm=[tuple(sum(1<<((d+s*i)%h) for i in bits(m)) for m in range(H+1))
          for d in range(h) for s in (-1,1)]
    def visit(c,j,u):
        if u==H:
            if min(tuple(sorted(p[m] for m in c)) for p in perm)==c:yield c
            return
        for k in range(j,len(masks)):
            m=masks[k]
            if m&~u and all(x&~(m|reduce(or_,c[:i]+c[i+1:],0)) for i,x in enumerate(c)):
                yield from visit(c+(m,),k+1,u|m)
    for c in visit((),0,0):
        q=len(c);F=(1<<q)-1
        perms={tuple(c.index(p[m]) for m in c) for p in perm if {p[m] for m in c}==set(c)}
        pairs=list(combinations(range(q),2))
        for s in range(1<<q):
            sym=[(sum(1<<p[i] for i in bits(s))^(F if sw else 0),p)
                 for p in perms for sw in (0,1)]
            if min(t for t,p in sym)!=s:continue
            cross=sum(1<<i for i,(u,v) in enumerate(pairs) if (s>>u^s>>v)&1)
            for e in range(1<<len(pairs)):
                if e&cross!=cross:continue
                if any(sum(1<<pairs.index(tuple(sorted((p[u],p[v]))))
                           for i,(u,v) in enumerate(pairs) if e>>i&1)<e
                       for t,p in sym if t==s):continue
                A=base
                for j,m in enumerate(c):
                    A=add(A,m|3<<h|sum(1<<(h+2+i) for i in range(j) if e>>pairs.index((i,j))&1))
                if not p6(A):
                    sides=tuple(1<<(h+t)|sum(1<<(h+2+i) for i in range(q) if (s>>i&1)==t)
                                for t in (0,1))
                    yield (c,s,e),A,sides

def priv(A,h,sides):
    need=[1<<(h+s) for s in (0,1) if sides[s].bit_count()>1]
    cand=[[m|v for m in range(1<<h) if not p6(add(A,m|v))] for v in need]
    def visit(X,j,ws):
        if j==len(need):
            yield ws,X
            return
        for m in cand[j]:
            for p in range(1<<j):
                w=m|p<<len(A);Y=add(X,w)
                if j==0 or not p6(Y):yield from visit(Y,j+1,ws+(w,))
    yield from visit(A,0,())

@lru_cache(None)
def cols(n):
    T=(1<<(1<<n))-1
    return tuple((T//((1<<(1<<i))+1))<<(1<<i) for i in range(n))

def board(A,h,c,sides):
    n=len(A);H=(1<<h)-1;B=sides[0]|sides[1];old=B.bit_length()
    f=(1<<(1<<n))-1;col=cols(n)
    @lru_cache(None)
    def cube(t,x):
        if not t:return f
        b=t&-t;z=col[b.bit_length()-1]
        return cube(t^b,x&~b)&(z if x&b else ~z)
    ps=[[(0,0,0)]]+[[] for _ in range(5)]
    def walk(v,U,F,hd,d):
        ps[d].append((U,hd,F|A[v]))
        if d<5:
            for w in bits(A[v]&~(U|F)):walk(w,U|1<<w,F|A[v],hd,d+1)
    for v in range(n):walk(v,1<<v,0,1<<v,1)
    def arms(l):
        return {(u|v,h,k) for j in range(l+1) for u,h,nu in ps[j]
                for v,k,nv in ps[l-j] if not (u|nu)&v}
    ok=f
    for t,i,j in arms(5):ok &= ~cube(t,i|j)
    ms=tuple(bits(ok))
    nbr=[sum(1<<(n+i) for i,m in enumerate(ms) if m>>v&1) for v in range(n)]
    ext=((1<<len(ms))-1)<<n
    @lru_cache(None)
    def face(t,x):
        if not t:return ext
        b=t&-t;z=nbr[b.bit_length()-1]
        return face(t^b,x&~b)&(z if x&b else ~z)
    adj=[a|1<<v|nbr[v] for v,a in enumerate(A)]+[ext|m for m in ms]
    for t,i,j in arms(4):
        u,v=face(t,i),face(t,j)
        if v:
            for k in bits(u):adj[k]&=~v
    anchors=3<<h;hitters=B^anchors
    incomplete=[H^reduce(or_,sub,0) for sub in combinations(c,len(c)-2)]
    pot=0;hitpot=0
    for i,m in enumerate(ms,n):
        if m>>old or not any(m&s==s for s in sides):continue
        if not m&H:
            if m&hitters!=hitters:continue
        else:
            if not arm(h,m&H) or any(m&u==u for u in incomplete):continue
            assert m&anchors==anchors
            hitpot|=1<<i
        pot|=1<<i
    valid=(1<<len(adj))-1
    for i,m in enumerate(ms,n):
        if not m&H and m&anchors and m&hitters!=hitters:
            valid&=~(1<<i)
        elif not m&H and not m&hitters and not adj[i]&hitpot:
            valid&=~(1<<i)
        elif not m&B and not adj[i]&pot:
            valid&=~(1<<i)
    cube.cache_clear();face.cache_clear()
    return ms,adj,valid

@lru_cache(None)
def layout(n):
    C=tuple(combinations_with_replacement(range(n),3)); L={c:i for i,c in enumerate(C)}
    T=tuple((x,y,z) for x in range(n) for y,z in combinations_with_replacement(range(n),2))
    S=tuple((x,y,z) for x,y in combinations_with_replacement(range(n),2) for z in range(n))
    return C,L,T,{c:i for i,c in enumerate(T)},S,{c:i for i,c in enumerate(S)}

def solve(A,h,c,sides):
    n=len(A);ms,adj,valid=board(A,h,c,sides)
    assert ms[0]==0
    if valid>>n&1:return "zero"
    C,L,T,TL,S,SL=layout(n)
    W=[valid&~(adj[x]|adj[y]|adj[z]) for x,y,z in C]
    D=[list(bits(a|1<<v)) for v,a in enumerate(A)]
    layers=None
    for d in range(100):
        if 0 in W:return d
        if layers is None:
            layers=([tuple(L[tuple(sorted((i,y,z)))] for i in D[x]) for x,y,z in T],
                    [tuple(TL[x,min(i,z),max(i,z)] for i in D[y]) for x,y,z in S],
                    [tuple(SL[x,y,i] for i in D[z]) for x,y,z in C])
        def back(w):
            a=0
            for r in bits(w):
                a|=adj[r]
                if a&valid==valid:break
            return a
        Q0={w:back(w) for w in set(W)}
        Q=[Q0[w] for w in W]
        for layer in layers:Q=[reduce(and_,map(Q.__getitem__,v)) for v in layer]
        V=[w&q for w,q in zip(W,Q)]
        if V==W:return "fixed"
        W=V
    raise AssertionError("iteration limit")

for h,budget in ((4,60),(5,76),(6,105)):
    rows=list(cores(h))
    random.Random(1600+h).shuffle(rows)
    totals=Counter(len(k[0]) for k,A,s in rows)
    print("C",h,"core orbits when every hitting biclique member has a hit/miss/miss arm",dict(totals),flush=True)
    bycore=Counter();byw=Counter();stuck=[]
    tt=time.monotonic()
    for key,A,sides in rows:
        c=key[0];q=len(c);ws=list(priv(A,h,sides))
        ds=[]
        for w,X in ws:
            d=solve(X,h,c,sides)
            byw[q,d]+=1;ds.append(d)
            if isinstance(d,str):
                if len(stuck)<4:stuck.append((key,w,d))
                break
        status=("impossible" if not ds else ds[-1] if isinstance(ds[-1],str) else max(ds))
        bycore[q,status]+=1
        if time.monotonic()-tt>budget:break
    print("by (minimum cover size, worst horizon or obstruction), stopping a core at first obstruction:",
          dict(bycore),"witness-board counts",dict(byw),"stubborn examples",stuck,
          "seconds",round(time.monotonic()-tt,1),flush=True)
```
