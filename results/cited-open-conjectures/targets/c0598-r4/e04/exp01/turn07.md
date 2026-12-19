```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache, reduce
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
        return bool(nxt) if d==5 else any(go(w,u|1<<w,f|A[v],d+1) for w in bits(nxt))
    return any(go(i,1<<i,0,1) for i in range(len(A)))

def cores(h):
    full=(1<<h)-1
    base=add(add(tuple(1<<((i-1)%h)|1<<((i+1)%h) for i in range(h)),0),1<<h)
    perms=[tuple(sum(1<<((d+s*i)%h) for i in bits(m)) for m in range(full+1))
           for d in range(h) for s in (-1,1)]
    for x,y in combinations(range(1,full),2):
        if x|y!=full or min(tuple(sorted((p[x],p[y]))) for p in perms)!=(x,y):continue
        swap=any(p[x]==y and p[y]==x for p in perms)
        for t,e,f in product((0,1),repeat=3):
            # First connector on side 0, second on side t; e,f are own-anchor edges.
            if swap and e>f:continue
            for z in ((1,) if t else (0,1)):
                A=add(add(base,x|((2|e)<<h)),y|((1<<(1-t)|f<<t|z<<2)<<h))
                if not p6(A):yield (x,y,t,e,f,z),A

@lru_cache(None)
def cols(n):
    T=(1<<(1<<n))-1
    return tuple((T//((1<<(1<<i))+1))<<(1<<i) for i in range(n))

def board(A,B):
    n=len(A)
    full=(1<<(1<<n))-1
    col=cols(n)
    @lru_cache(None)
    def cube(t,h):
        if not t:return full
        b=t&-t
        z=col[b.bit_length()-1]
        return cube(t^b,h&~b)&(z if h&b else ~z)
    ps=[[(0,0,0)]]+[[] for _ in range(5)]
    def walk(v,U,F,h,d):
        ps[d].append((U,h,F|A[v]))
        if d<5:
            for w in bits(A[v]&~(U|F)):walk(w,U|1<<w,F|A[v],h,d+1)
    for v in range(n):walk(v,1<<v,0,1<<v,1)
    def arms(l):
        return {(u|v,h,k) for j in range(l+1) for u,h,nu in ps[j]
                for v,k,nv in ps[l-j] if not (u|nu)&v}
    ok=full&~cube(B,0)
    for t,h,k in arms(5):ok &= ~cube(t,h|k)
    masks=tuple(bits(ok))
    contacts=[sum(1<<(n+i) for i,m in enumerate(masks) if m>>v&1) for v in range(n)]
    ext=((1<<len(masks))-1)<<n
    @lru_cache(None)
    def face(t,h):
        if not t:return ext
        b=t&-t
        z=contacts[b.bit_length()-1]
        return face(t^b,h&~b)&(z if h&b else ~z)
    adj=[a|1<<v|contacts[v] for v,a in enumerate(A)]+[ext|m for m in masks]
    for t,h,k in arms(4):
        u,v=face(t,h),face(t,k)
        if v:
            for i in bits(u):adj[i]&=~v
    cube.cache_clear()
    face.cache_clear()
    return masks,adj

@lru_cache(None)
def triples(n):
    C=tuple(combinations_with_replacement(range(n),3))
    lookup={c:i for i,c in enumerate(C)}
    index=[[[lookup[tuple(sorted((x,y,z)))] for z in range(n)] for y in range(n)] for x in range(n)]
    return C,lookup,index

def solve(A,B,parent=None,target=None):
    n=len(A)
    masks,adj=board(A,B)
    C,L,I=triples(n)
    full=(1<<len(adj))-1
    W=[full&~(adj[x]|adj[y]|adj[z]) for x,y,z in C]
    if parent:
        pm,pw,root=parent
        old=n-1
        mi={m:old+i for i,m in enumerate(pm)}
        projection=list(range(old))+[mi[root]]+[mi[m&((1<<old)-1)] for m in masks]
        groups=[0]*(old+len(pm))
        for i,j in enumerate(projection):groups[j]|=1<<i
        _,PL,_=triples(old)
        lifted={}
        for i,c in enumerate(C):
            if c[2]==old:continue
            w=pw[PL[c]]
            if w not in lifted:lifted[w]=reduce(or_,(groups[r] for r in bits(w)),0)
            W[i]&=lifted[w]
    closed=[tuple(bits(a|1<<i)) for i,a in enumerate(A)]
    depth=0
    while True:
        if target and not (W[L[target[0]]]>>target[1]&1):return False,depth
        if not any(W):break
        def back(w):
            z=0
            for r in bits(w):
                z|=adj[r]
                if z==full:break
            return z
        trans={w:back(w) for w in set(W)}
        P=[trans[w] for w in W]
        T=[[[reduce(and_,(P[I[i][y][z]] for i in closed[x])) for z in range(n)]
            for y in range(n)] for x in range(n)]
        S={(x,y):[reduce(and_,(T[x][i][z] for i in closed[y])) for z in range(n)]
           for x,y in combinations_with_replacement(range(n),2)}
        V=[w&reduce(and_,(S[x,y][i] for i in closed[z])) for w,(x,y,z) in zip(W,C)]
        if V==W:break
        W=V
        depth+=1
    return (True,depth) if target else (masks,W)

for h,budget in ((4,64),(5,76),(6,108)):
    rows=list(cores(h))
    assert len(rows)=={4:54,5:80,6:208}[h],(h,len(rows))
    import random
    random.Random(604+h).shuffle(rows)
    start=time.monotonic()
    counts=Counter()
    witnesses={}
    maxdepth=0
    for key,A in rows:
        n=len(A)
        B=15<<h
        ms,W=solve(A,B)
        if not any(W):
            counts["base exclusion"]+=1
        else:
            _,L,_=triples(n)
            placements=[tuple(v for v in range(h,n) if v!=vac) for vac in (h,h+1)]
            placements.sort(key=lambda c:W[L[c]].bit_count())
            survived=[]
            for c in placements:
                ns=list(bits(W[L[c]]))
                assert all(i>=n and (ms[i-n]&B)==(B^sum(1<<v for v in c)) for i in ns)
                for i in ns:
                    r=ms[i-n]
                    alive,d=solve(add(A,r),B,parent=(ms,W,r),target=(c,n))
                    counts["named starts tested"]+=1
                    maxdepth=max(maxdepth,d)
                    if alive:
                        survived.append((c,r))
                        break
                else:
                    counts["adaptive exclusion"]+=1
                    witnesses.setdefault("excluded",(key,c,len(ns)))
                    break
            else:
                counts["stubborn"]+=1
                witnesses.setdefault("stubborn",(key,survived))
        counts["finished cores"]+=1
        if time.monotonic()-start>budget:break
    print("C",h,"entire dominating biclique of size four; counts",dict(counts),
          "of",len(rows),"core orbits; greatest child horizon",maxdepth,
          "examples",witnesses,"seconds",round(time.monotonic()-start,1),flush=True)
```
