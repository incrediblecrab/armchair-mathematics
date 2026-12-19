```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache, reduce
from operator import or_, and_
from collections import Counter

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return tuple(x | ((m>>i & 1)<<len(A)) for i,x in enumerate(A))+(m,)

def p6(A):
    def dfs(v,U,F,d):
        nxt=A[v]&~(U|F)
        return bool(nxt) if d==5 else any(dfs(w,U|1<<w,F|A[v],d+1) for w in bits(nxt))
    return any(dfs(v,1<<v,0,1) for v in range(len(A)))

pairs=list(combinations(range(4),2))
def cores():
    for s in range(16):
        sides=tuple(1<<(4+t)|sum(1<<(6+i) for i in range(4) if (s>>i&1)==t) for t in (0,1))
        cross=sum(1<<j for j,(u,v) in enumerate(pairs) if (s>>u ^ s>>v)&1)
        for e in range(64):
            if e&cross!=cross: continue
            orbit=[]
            for d,sign in product(range(4),(-1,1)):
                p=[(d+sign*i)%4 for i in range(4)]
                t=sum(1<<p[i] for i in bits(s))
                f=sum(1<<pairs.index(tuple(sorted((p[i],p[j]))))
                      for k,(i,j) in enumerate(pairs) if e>>k&1)
                orbit.extend(((t,f),(15^t,f)))
            if min(orbit)!=(s,e): continue
            A=(10,5,10,5)
            A=add(add(A,0),16)
            for i in range(4):
                A=add(A,(1<<i)|48|sum(1<<(6+j) for j in range(i)
                                       if e>>pairs.index((j,i))&1))
            if not p6(A): yield (s,e),A,sides

@lru_cache(None)
def columns(n):
    T=(1<<(1<<n))-1
    return tuple((T//((1<<(1<<i))+1))<<(1<<i) for i in range(n))

def extension_tests(A):
    n=len(A)
    full=(1<<(1<<n))-1
    col=columns(n)
    @lru_cache(None)
    def cube(t,h):
        if not t:return full
        b=t&-t
        z=col[b.bit_length()-1]
        return cube(t^b,h&~b)&(z if h&b else ~z)
    paths=[[(0,0,0)]]+[[] for _ in range(5)]
    def walk(v,U,F,h,d):
        paths[d].append((U,h,F|A[v]))
        if d<5:
            for w in bits(A[v]&~(F|U)):
                walk(w,U|1<<w,F|A[v],h,d+1)
    for v in range(n):walk(v,1<<v,0,1<<v,1)
    bad=0
    for j in range(3):
        for u,h,nu in paths[j]:
            for v,k,nv in paths[5-j]:
                if not (u|nu)&v: bad|=cube(u|v,h|k)
    ok=full&~bad
    # r,s miss A, r~s, d~r, d!~s. A-d-r or A-d-r-s can
    # contain a P6 ending in the fresh tail precisely via an induced arm.
    inhibit=[reduce(or_,(cube(u,h) for u,h,_ in paths[k]),0) for k in (4,3)]
    result=(ok, ok&~inhibit[0],ok&~(inhibit[0]|inhibit[1]))
    cube.cache_clear()
    return result

def witnesses(A,sides):
    need=[t for t in range(2) if sides[t].bit_count()>1]
    def visit(B,j,seq):
        if j==len(need):
            yield B,seq
            return
        for m in range(16):
            for p in range(1<<j):
                w=m|1<<(4+need[j])|p<<10
                X=add(B,w)
                if not p6(X): yield from visit(X,j+1,seq+(w,))
    yield from visit(A,0,())

def exact_game(A,k):
    n=len(A)
    C=list(combinations_with_replacement(range(n),k))
    closed=[a|1<<v for v,a in enumerate(A)]
    f=(1<<n)-1
    W=[f&~reduce(or_,(closed[i] for i in c)) for c in C]
    I={c:i for i,c in enumerate(C)}
    moves=[{I[tuple(sorted(d))] for d in product(*(bits(closed[i]) for i in c))} for c in C]
    hist=[]
    while True:
        hist.append((sum(x.bit_count() for x in W),sum(not x for x in W)))
        pre={w:reduce(or_,(closed[r] for r in bits(w)),0) for w in set(W)}
        V=[w & reduce(and_,(pre[W[j]] for j in D),f) for w,D in zip(W,moves)]
        if W==V: break
        W=V
    return hist

rows=list(cores())
assert len(rows)==9
best=None
for key,A,sides in rows:
    H=Counter()
    for B,ws in witnesses(A,sides):
        n=len(B)
        ok,tail1,tail2=extension_tests(B)
        # d is a new biclique vertex, so misses all anchor-private witnesses.
        # Its edges to its own side are unrestricted.
        eligible={m for m in range(1<<10) if any(m&S==S for S in sides)}
        cand=[sorted(m for m in eligible if T>>m&1) for T in (ok,tail1,tail2)]
        H["witness configurations"]+=1
        for i,L in enumerate(cand):
            H["configurations with extension "+str(i)]+=bool(L)
            H["masks "+str(i)]+=len(L)
        if cand[2]:
            # Rank finite seeds by how poorly three vertices dominate; later
            # verify the selected realization independently and solve its game.
            for m in cand[2]:
                X=add(add(add(B,m),1<<n),1<<(n+1))
                D=[a|1<<i for i,a in enumerate(X)]
                g=min((len(X)-(D[i]|D[j]|D[k]).bit_count())
                      for i,j,k in combinations(range(len(X)),3))
                item=(g,len(X),key,ws,m,X)
                if best is None or item>best:best=item
    print("C4 singleton cover; (side bits, connector edge bits)",key,dict(H),flush=True)

if best:
    g,n,key,ws,m,X=best
    assert not p6(X)
    print("finite escapable-tail seed:",key,"private masks",ws,"extra biclique mask",m,
          "r adjacent only to d,s; s only to r; order",n,
          "minimum undominated by three",g)
    print("concrete exact three-cop fixed point (safe states, winning starts) by horizon:",
          exact_game(X,3),flush=True)
```

