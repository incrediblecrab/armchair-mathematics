```python
from itertools import combinations, combinations_with_replacement, product
from functools import reduce, lru_cache
from operator import or_, and_
from collections import Counter
import time

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def add(A,m):
    return tuple(a|((m>>i&1)<<len(A)) for i,a in enumerate(A))+(m,)

def p6(A):
    def go(v,u,f,d):
        nxt=A[v]&~(u|f)
        if d==5:return bool(nxt)
        return any(go(w,u|1<<w,f|A[v],d+1) for w in bits(nxt))
    return any(go(v,1<<v,0,1) for v in range(len(A)))

def core(h,split,e):
    c=(5,9,18) if h==5 else (9,18,36)
    A=add(add(tuple(1<<((i-1)%h)|1<<((i+1)%h) for i in range(h)),0),1<<h)
    ss=[1<<h,1<<(h+1)]
    op=[(i,j) for i,j in combinations(range(3),2) if not ((split>>i^split>>j)&1)]
    for j,m in enumerate(c):
        s=(split>>j)&1
        A=add(A,m|3<<h|sum(1<<(h+2+i) for i in range(j)
                           if ((split>>i^split>>j)&1) or e>>op.index((i,j))&1))
        ss[s]|=1<<(h+2+j)
    assert not p6(A)
    return A,tuple(ss)

def private(h,A,ss):
    n=len(A)
    need=[h+s for s in (0,1) if ss[s].bit_count()>1]
    def visit(X,j,ws):
        if j==len(need):
            yield ws,X
            return
        for holes in range(1<<h):
            for pw in range(1<<j):
                w=holes|1<<need[j]|pw<<n
                Y=add(X,w)
                if not p6(Y):yield from visit(Y,j+1,ws+(w,))
    yield from visit(A,0,())

@lru_cache(None)
def cols(n):
    T=(1<<(1<<n))-1
    return tuple((T//((1<<(1<<i))+1))<<(1<<i) for i in range(n))

def board(A,h,ss):
    n=len(A);H=(1<<h)-1;B=ss[0]|ss[1];old=h+5
    full=(1<<(1<<n))-1;col=cols(n)
    @lru_cache(None)
    def cube(t,x):
        if not t:return full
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
    ok=full
    for t,i,j in arms(5):ok &= ~cube(t,i|j)
    ms=tuple(bits(ok))
    contacts=[sum(1<<(n+i) for i,m in enumerate(ms) if m>>v&1) for v in range(n)]
    ext=((1<<len(ms))-1)<<n
    @lru_cache(None)
    def face(t,x):
        if not t:return ext
        b=t&-t;z=contacts[b.bit_length()-1]
        return face(t^b,x&~b)&(z if x&b else ~z)
    adj=[a|1<<v|contacts[v] for v,a in enumerate(A)]+[ext|m for m in ms]
    for t,i,j in arms(4):
        u,v=face(t,i),face(t,j)
        if v:
            for k in bits(u):adj[k]&=~v
    anchors=3<<h;hitters=7<<(h+2)
    pot=0;hitpot=0
    for i,m in enumerate(ms,n):
        if m>>old or (m&H).bit_count()>2 or not any(m&s==s for s in ss):continue
        if not m&H and (m&hitters)!=hitters:continue
        if m&H:
            assert m&anchors==anchors
            hitpot|=1<<i
        pot|=1<<i
    valid=(1<<len(adj))-1
    for i,m in enumerate(ms,n):
        if not m&H and (m&anchors) and m&hitters!=hitters:
            valid &= ~(1<<i)
        elif not m&H and not m&hitters and not adj[i]&hitpot:
            valid &= ~(1<<i)
        elif not m&B and not adj[i]&pot:
            valid &= ~(1<<i)
    cube.cache_clear();face.cache_clear()
    return ms,adj,valid

@lru_cache(None)
def layout(n):
    C=tuple(combinations_with_replacement(range(n),3)); L={c:i for i,c in enumerate(C)}
    T=tuple((x,y,z) for x in range(n) for y,z in combinations_with_replacement(range(n),2))
    S=tuple((x,y,z) for x,y in combinations_with_replacement(range(n),2) for z in range(n))
    return C,L,T,{c:i for i,c in enumerate(T)},S,{c:i for i,c in enumerate(S)}

def solve(A,h,ss):
    n=len(A)
    ms,adj,valid=board(A,h,ss)
    if valid>>n&1:
        assert ms[0]==0
        return "zero",1
    C,L,T,TL,S,SL=layout(n)
    W=[valid&~(adj[x]|adj[y]|adj[z]) for x,y,z in C]
    D=[list(bits(a|1<<v)) for v,a in enumerate(A)]
    layers=None
    for d in range(100):
        if 0 in W:return d,C[W.index(0)]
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
        if V==W:
            i=min(range(len(W)),key=lambda i:W[i].bit_count())
            return "fixed",(C[i],W[i].bit_count(),
                            [ms[r-n] if r>=n else ("core",r) for r in bits(W[i])][:3])
        W=V
    raise AssertionError("iteration limit")

for h,keys in ((5,[(0,i) for i in (0,2,3,6,7)]+[(s,e) for s in (4,2) for e in (0,1)]),
               (6,[(0,i) for i in (0,3,7)]+[(4,e) for e in (0,1)])):
    tt=time.monotonic()
    for s,e in keys:
        A,ss=core(h,s,e)
        ws=list(private(h,A,ss))
        hist=Counter();examples={}
        for w,X in ws:
            d,x=solve(X,h,ss)
            hist[d]+=1
            examples.setdefault(d,(w,x))
        print("C",h,"split",s,"optional edges",e,"private-anchor extensions",len(ws),
              "status counts",dict(hist),
              "stubborn examples",{d:examples[d] for d in ("zero","fixed") if d in examples},
              flush=True)
        if time.monotonic()-tt>107:break
    print("seconds",round(time.monotonic()-tt,1),flush=True)
```
