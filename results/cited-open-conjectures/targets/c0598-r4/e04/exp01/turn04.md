```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache, reduce
from operator import or_, and_
from collections import Counter
import random, time

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return tuple(x | ((m>>i & 1)<<len(A)) for i,x in enumerate(A))+(m,)

def p6(A):
    def dfs(v,used,blocked,d):
        nxt = A[v] & ~(used|blocked)
        if d == 5: return bool(nxt)
        return any(dfs(w,used|1<<w,blocked|A[v],d+1) for w in bits(nxt))
    return any(dfs(v,1<<v,0,1) for v in range(len(A)))

def cores(h):
    full = (1<<h)-1
    base = add(add(tuple(1<<((i-1)%h)|1<<((i+1)%h) for i in range(h)),0),1<<h)
    opts = {m:[(s,e) for s,e in product(range(2),repeat=2)
               if not p6(add(base,m|((1<<(1-s)|e<<s)<<h)))] for m in range(1,full+1)}
    ms = [m for m in opts if opts[m]]
    ds = [tuple(sum(1<<((d+s*i)%h) for i in bits(m)) for m in range(full+1))
          for d in range(h) for s in (-1,1)]
    def covers(c,j,u):
        if u == full:
            if all(c<=tuple(sorted(p[m] for m in c)) for p in ds): yield c
            return
        for k in range(j,len(ms)):
            m=ms[k]
            if m&~u and all(x&~(m|reduce(or_,c[:i]+c[i+1:],0)) for i,x in enumerate(c)):
                yield from covers(c+(m,),k+1,u|m)
    for c in covers((),0,0):
        q=len(c)
        ps={tuple(c.index(p[m]) for m in c) for p in ds if {p[m] for m in c}==set(c)}
        for a in product(*(opts[m] for m in c)):
            sym=[(tuple((a[i][0]^sw,a[i][1]) for i in p),p) for p in ps for sw in (0,1)]
            if min(t for t,p in sym)!=a: continue
            autos=[p for t,p in sym if t==a]
            opt=[(i,j) for i,j in combinations(range(q),2) if a[i][0]==a[j][0]]
            for ee in range(1<<len(opt)):
                E={v for k,v in enumerate(opt) if ee>>k&1}
                if any(sum(1<<opt.index(tuple(sorted((p[i],p[j])))) for i,j in E)<ee
                       for p in autos): continue
                A=base
                for j,(s,e) in enumerate(a):
                    m=c[j]|((1<<(1-s)|e<<s)<<h)
                    A=add(A,m|sum(1<<(h+2+i) for i in range(j)
                                  if a[i][0]!=s or (i,j) in E))
                if not p6(A):
                    sides=tuple(1<<(h+s)|sum(1<<(h+2+i) for i in range(q) if a[i][0]==s)
                                for s in range(2))
                    yield (c,a,ee),A,sides

@lru_cache(None)
def columns(n):
    T=1<<(1<<n)
    return tuple(((T-1)//((1<<(1<<i))+1))<<(1<<i) for i in range(n))

def board(A,sides,complete):
    n=len(A)
    full=(1<<(1<<n))-1
    col=columns(n)
    @lru_cache(None)
    def cube(t,h):
        if not t: return full
        b=t&-t
        return cube(t^b,h&~b) & (col[b.bit_length()-1] if b&h else ~col[b.bit_length()-1])
    paths=[[(0,0,0)]]+[[] for _ in range(5)]
    def walk(v,U,blocked,head,d):
        paths[d].append((U,head,blocked|A[v]))
        if d<5:
            for w in bits(A[v]&~(U|blocked)):
                walk(w,U|1<<w,blocked|A[v],head,d+1)
    for v in range(n): walk(v,1<<v,0,1<<v,1)
    def arms(l):
        return {(u|v,h,k) for j in range(l+1) for u,h,nu in paths[j]
                for v,k,nv in paths[l-j] if not (u|nu)&v}
    B=sides[0]|sides[1]
    ok=full & (~cube(B,0) if complete else full)
    for t,h,k in arms(5): ok &= ~cube(t,h|k)
    masks=list(bits(ok))
    # Compress type indices before constructing the move relation.
    xy=sorted(arms(4))
    contacts=[sum(1<<(n+i) for i,m in enumerate(masks) if m>>v&1) for v in range(n)]
    ext=((1<<len(masks))-1)<<n
    @lru_cache(None)
    def face(t,h):
        if not t:return ext
        b=t&-t
        z=contacts[b.bit_length()-1]
        return face(t^b,h&~b)&(z if h&b else ~z)
    adj=[a|1<<v|contacts[v] for v,a in enumerate(A)]+[ext|m for m in masks]
    for t,h,k in xy:
        u,v=face(t,h),face(t,k)
        if v:
            for i in bits(u): adj[i]&=~v
    valid=(1<<len(adj))-1
    if not complete:
        possible=reduce(or_,(face(s,s) for s in sides))
        for i,m in enumerate(masks,n):
            if not m&B and not adj[i]&possible: valid &= ~(1<<i)
    cube.cache_clear()
    face.cache_clear()
    return masks,adj,valid

def game(A,sides,complete,check=False):
    n=len(A)
    masks,adj,valid=board(A,sides,complete)
    if check:
        assert set(masks)=={m for m in range(1<<n) if (not complete or m&(sides[0]|sides[1]))
                           and not p6(add(A,m))}
        for i,m in enumerate(masks,n):
            X=add(A,m)
            for j,k in enumerate(masks,n):
                assert bool(adj[i] & (1<<j)) != p6(add(X,k|1<<n))
    C=list(combinations_with_replacement(range(n),3))
    W={c:valid&~(adj[c[0]]|adj[c[1]]|adj[c[2]]) for c in C}
    zero=(n+masks.index(0)) if 0 in masks else -1
    if zero>=0 and valid>>zero&1: return "zero",None
    closed=[tuple(bits(a|1<<i)) for i,a in enumerate(A)]
    index={(x,y,z):tuple(sorted((x,y,z))) for x,y,z in product(range(n),repeat=3)}
    for d in range(100):
        best=min(C,key=lambda c:W[c].bit_count())
        if not W[best]: return d,best
        def back(w):
            z=0
            for r in bits(w):
                z|=adj[r]
                if z&valid==valid: break
            return z
        pre={w:back(w) for w in set(W.values())}
        Q={key:pre[W[c]] for key,c in index.items()}
        T={(x,y,z):reduce(and_,(Q[i,y,z] for i in closed[x]))
           for x in range(n) for y in range(n) for z in range(y,n)}
        S={(x,y,z):reduce(and_,(T[x,min(i,z),max(i,z)] for i in closed[y]))
           for x,y in combinations_with_replacement(range(n),2) for z in range(n)}
        V={(x,y,z):W[x,y,z]&reduce(and_,(S[x,y,i] for i in closed[z])) for x,y,z in C}
        if V==W: return "fixed",(best,W[best].bit_count())
        W=V
    raise AssertionError("horizon limit")

for h in (4,5,6):
    rows=list(cores(h))
    assert len(rows)=={4:146,5:208,6:930}[h]
    random.Random(100+h).shuffle(rows)
    hist=Counter()
    examples={}
    began=time.monotonic()
    for j,(key,A,sides) in enumerate(rows):
        for complete in (True,False):
            d,w=game(A,sides,complete,check=(h==4 and j==0 and complete))
            hist[complete,d]+=1
            examples.setdefault((complete,d),(key,w))
        if time.monotonic()-began>55: break
    print("C",h,"tested",j+1,"of",len(rows),"core orbits; (entire biclique named, horizon):",
          dict(hist),flush=True)
    for k,v in examples.items(): print(k,v)
    print("elapsed",round(time.monotonic()-began,1),flush=True)
```
