```python
from itertools import combinations, combinations_with_replacement, product
from functools import reduce, lru_cache
from operator import or_, and_
from collections import Counter

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def add(A,m):
    return tuple(x|((m>>i&1)<<len(A)) for i,x in enumerate(A))+(m,)

def p6(A):
    def go(v,used,blocked,d):
        nxt=A[v]&~(used|blocked)
        if d==5:return bool(nxt)
        return any(go(w,used|1<<w,blocked|A[v],d+1) for w in bits(nxt))
    return any(go(v,1<<v,0,1) for v in range(len(A)))

def cores(h,accepted):
    F=(1<<h)-1
    H=tuple(1<<((i-1)%h)|1<<((i+1)%h) for i in range(h))
    base=add(add(H,0),1<<h)
    opts={m:[(s,e) for s,e in product(range(2),repeat=2)
             if not p6(add(base,m|((1<<(1-s)|e<<s)<<h)))] for m in accepted if m}
    masks=sorted(m for m in opts if opts[m])
    ds=[tuple(sum(1<<((d+s*i)%h) for i in bits(m)) for m in range(F+1))
        for d in range(h) for s in (-1,1)]
    def covers(c,j,u):
        if u==F:
            if all(c<=tuple(sorted(p[m] for m in c)) for p in ds):yield c
            return
        for k in range(j,len(masks)):
            m=masks[k]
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

def board(A):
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
    ok=full
    for t,i,j in arms(5):ok &= ~cube(t,i|j)
    ms=tuple(bits(ok))
    contacts=[sum(1<<(n+i) for i,m in enumerate(ms) if m>>v&1) for v in range(n)]
    ext=((1<<len(ms))-1)<<n
    @lru_cache(None)
    def face(t,h):
        if not t:return ext
        b=t&-t
        return face(t^b,h&~b)&(contacts[b.bit_length()-1] if h&b else ~contacts[b.bit_length()-1])
    adj=[a|1<<v|contacts[v] for v,a in enumerate(A)]+[ext|m for m in ms]
    for t,i,j in arms(4):
        u,v=face(t,i),face(t,j)
        if v:
            for k in bits(u):adj[k]&=~v
    cube.cache_clear()
    face.cache_clear()
    return ms,adj

@lru_cache(None)
def layouts(A):
    n=len(A)
    D=[list(bits(a|1<<v)) for v,a in enumerate(A)]
    C=tuple(combinations_with_replacement(range(n),3))
    L={c:i for i,c in enumerate(C)}
    T=tuple((x,y,z) for x in range(n) for y,z in combinations_with_replacement(range(n),2))
    S=tuple((x,y,z) for x,y in combinations_with_replacement(range(n),2) for z in range(n))
    IT={c:i for i,c in enumerate(T)};IS={c:i for i,c in enumerate(S)}
    return C,([tuple(L[tuple(sorted((i,y,z)))] for i in D[x]) for x,y,z in T],
              [tuple(IT[x,min(i,z),max(i,z)] for i in D[y]) for x,y,z in S],
              [tuple(IS[x,y,i] for i in D[z]) for x,y,z in C])

def solve(A,h,c,sides,accepted,ms,adj):
    n=len(A);H=(1<<h)-1;B=sides[0]|sides[1];q=len(c)
    sub=[reduce(or_,t,0) for t in combinations(c,q-2)] if q>=2 else []
    pot=sum(1<<i for i,m in enumerate(ms,n) if (m&H) in accepted and
            any(m&s==s for s in sides) and all((m|u)&H!=H for u in sub))
    valid=(1<<len(adj))-1
    for i,m in enumerate(ms,n):
        if not m&B and not adj[i]&pot:valid&=~(1<<i)
    zero=n+ms.index(0)
    if valid>>zero&1:return "zero",(adj[zero]&pot).bit_count()
    C,layers=layouts(A)
    W=[valid&~(adj[x]|adj[y]|adj[z]) for x,y,z in C]
    for depth in range(100):
        if 0 in W:return depth,C[W.index(0)]
        def back(w):
            z=0
            for i in bits(w):
                z|=adj[i]
                if z&valid==valid:break
            return z
        pre={w:back(w) for w in set(W)}
        Q=[pre[w] for w in W]
        for layer in layers:
            Q=[reduce(and_,map(Q.__getitem__,idx)) for idx in layer]
        V=[w&q for w,q in zip(W,Q)]
        if W==V:return "fixed",min(w.bit_count() for w in W)
        W=V
    raise AssertionError("iteration limit")

for h in (4,5,6):
    H=(1<<h)-1
    # Restrictions are only on members of the dominating biclique;
    # all ordinary exterior vertices keep every P6-compatible hole mask.
    families={
        "at most one": {m for m in range(H+1) if m.bit_count()<=1},
        "at most two": {m for m in range(H+1) if m.bit_count()<=2},
        "independent on hole": {m for m in range(H+1) if not m&(((m<<1)&H)|(m>>(h-1)))},
    }
    hist={k:Counter() for k in families}
    example={}
    for key,A,sides in cores(h,set.union(*families.values())):
        c=key[0]
        ms,adj=board(A)
        for label,ac in families.items():
            if not all(m in ac for m in c):continue
            d,x=solve(A,h,c,sides,ac,ms,adj)
            hist[label][len(c),d]+=1
            example.setdefault((label,d),(key,x))
        layouts.cache_clear()
    for label,counts in hist.items():
        print("C",h,label,"orbit counts by (minimum cover size,horizon/obstruction)",dict(counts))
        for d in ("zero","fixed"):
            if (label,d) in example:print("  seed",d,example[label,d])
        ds=[d for q,d in counts if isinstance(d,int)]
        if ds:print("  largest certified horizon",max(ds),example[label,max(ds)])
    print(flush=True)
```
