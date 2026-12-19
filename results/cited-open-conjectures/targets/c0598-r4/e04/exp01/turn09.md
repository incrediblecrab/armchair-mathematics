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
    return any(go(i,1<<i,0,1) for i in range(len(A)))

def cores(h):
    full=(1<<h)-1
    base=add(add(tuple(1<<((i-1)%h)|1<<((i+1)%h) for i in range(h)),0),1<<h)
    opts={m:[(s,e) for s,e in product(range(2),repeat=2)
             if not p6(add(base,m|((1<<(1-s)|e<<s)<<h)))] for m in range(1,full+1)}
    ms=[m for m in opts if opts[m]]
    ds=[tuple(sum(1<<((d+s*i)%h) for i in bits(m)) for m in range(full+1))
        for d in range(h) for s in (-1,1)]
    def covers(c,j,u):
        if u==full:
            if all(c<=tuple(sorted(p[m] for m in c)) for p in ds):yield c
            return
        for k in range(j,len(ms)):
            m=ms[k]
            if m&~u and all(x&~(m|reduce(or_,c[:i]+c[i+1:],0)) for i,x in enumerate(c)):
                yield from covers(c+(m,),k+1,u|m)
    for c in covers((),0,0):
        q=len(c)
        ps={tuple(c.index(p[m]) for m in c) for p in ds if {p[m] for m in c}==set(c)}
        for ass in product(*(opts[m] for m in c)):
            sym=[(tuple((ass[i][0]^sw,ass[i][1]) for i in p),p) for p in ps for sw in (0,1)]
            if min(t for t,p in sym)!=ass:continue
            autos=[p for t,p in sym if t==ass]
            opt=[(i,j) for i,j in combinations(range(q),2) if ass[i][0]==ass[j][0]]
            for ee in range(1<<len(opt)):
                E={v for k,v in enumerate(opt) if ee>>k&1}
                if any(sum(1<<opt.index(tuple(sorted((p[i],p[j])))) for i,j in E)<ee
                       for p in autos):continue
                A=base
                for j,(s,e) in enumerate(ass):
                    m=c[j]|((1<<(1-s)|e<<s)<<h)
                    A=add(A,m|sum(1<<(h+2+i) for i in range(j)
                                  if ass[i][0]!=s or (i,j) in E))
                if not p6(A):
                    sides=tuple(1<<(h+s)|sum(1<<(h+2+i) for i in range(q) if ass[i][0]==s)
                                for s in range(2))
                    yield (c,ass,ee),A,sides

@lru_cache(None)
def cols(n):
    T=(1<<(1<<n))-1
    return tuple((T//((1<<(1<<i))+1))<<(1<<i) for i in range(n))

def board(A,sides,h,c):
    n=len(A)
    full=(1<<(1<<n))-1
    col=cols(n)
    @lru_cache(None)
    def cube(t,hits):
        if not t:return full
        b=t&-t
        z=col[b.bit_length()-1]
        return cube(t^b,hits&~b)&(z if hits&b else ~z)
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
    masks=tuple(bits(ok))
    faces=[sum(1<<(n+i) for i,m in enumerate(masks) if m>>v&1) for v in range(n)]
    ext=((1<<len(masks))-1)<<n
    @lru_cache(None)
    def face(t,hits):
        if not t:return ext
        b=t&-t
        z=faces[b.bit_length()-1]
        return face(t^b,hits&~b)&(z if hits&b else ~z)
    adj=[a|1<<v|faces[v] for v,a in enumerate(A)]+[ext|m for m in masks]
    for t,i,j in arms(4):
        u,v=face(t,i),face(t,j)
        if v:
            for k in bits(u):adj[k]&=~v
    # c is now a minimum-cardinality cover by vertices of the ENTIRE
    # dominating biclique. One unnamed member and any q-2 named members
    # may not cover the hole. No such restriction is put on ordinary vertices.
    q=len(c);hole=(1<<h)-1
    missing={hole^reduce(or_,sub,0) for sub in combinations(c,q-2)} if q>=2 else set()
    pot=face(sides[0],sides[0])|face(sides[1],sides[1])
    for m in missing:pot&=~face(m,m)
    B=sides[0]|sides[1]
    valid=(1<<len(adj))-1
    for i,m in enumerate(masks,n):
        if not m&B and not adj[i]&pot:valid&=~(1<<i)
    cube.cache_clear()
    face.cache_clear()
    return masks,adj,valid,pot

@lru_cache(None)
def triples(n):
    C=tuple(combinations_with_replacement(range(n),3))
    L={c:i for i,c in enumerate(C)}
    I=tuple(tuple(tuple(L[tuple(sorted((x,y,z)))] for z in range(n))
                  for y in range(n)) for x in range(n))
    return C,I

def solve(A,h,c,sides):
    ms,adj,valid,pot=board(A,sides,h,c)
    n=len(A)
    z=n+ms.index(0)
    if valid>>z&1:
        assert adj[z]>>z&1
        return "zero",(),(adj[z]&pot).bit_count()
    C,I=triples(n)
    W=[valid&~(adj[x]|adj[y]|adj[z]) for x,y,z in C]
    D=[tuple(bits(a|1<<i)) for i,a in enumerate(A)]
    for depth in range(100):
        if 0 in W:return depth,C[W.index(0)],0
        def back(w):
            z=0
            for r in bits(w):
                z|=adj[r]
                if z&valid==valid:break
            return z
        pre={w:back(w) for w in set(W)}
        Q=[pre[w] for w in W]
        T=[[[reduce(and_,(Q[I[i][y][z]] for i in D[x])) for z in range(n)]
            for y in range(n)] for x in range(n)]
        S={(x,y):[reduce(and_,(T[x][i][z] for i in D[y])) for z in range(n)]
           for x,y in combinations_with_replacement(range(n),2)}
        V=[w&reduce(and_,(S[x,y][i] for i in D[z])) for w,(x,y,z) in zip(W,C)]
        if W==V:
            i=min(range(len(W)),key=lambda i:W[i].bit_count())
            return "fixed",C[i],W[i].bit_count()
        W=V
    raise AssertionError("horizon limit")

for h in (4,5,6):
    start=time.monotonic()
    hist=Counter()
    example={}
    zrange={}
    for key,A,sides in cores(h):
        c=key[0];q=len(c)
        r,place,num=solve(A,h,c,sides)
        hist[q,r]+=1
        if r=="zero":
            lo,hi=zrange.get(q,(num,num))
            zrange[q]=(min(lo,num),max(hi,num))
        if (q,r) not in example:example[q,r]=(key,place,num)
    assert sum(hist.values())=={4:146,5:208,6:930}[h]
    print("C",h,"minimum-cover restricted unnamed biclique, no private-neighbor assumption")
    for q in sorted({q for q,r in hist}):
        print(" q",q,"count by horizon (0 = win on first cop turn), or obstruction:",
              {r:k for (s,r),k in hist.items() if s==q},
              "zero dominator count range",zrange.get(q))
        for r in ("zero","fixed"):
            if (q,r) in example:print("  example",r,example[q,r])
        ds=[r for s,r in hist if s==q and isinstance(r,int)]
        if ds:print("  maximum certified horizon example",max(ds),example[q,max(ds)])
    print("seconds",round(time.monotonic()-start,1),flush=True)
```
