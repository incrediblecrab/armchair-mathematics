```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
import time

# Audit the four-vertex prerequisite with ALL named three-cop moves, not
# just vacancy transfers. A locally complete vacancy pattern is not evasion.
E=tuple(combinations(range(4),2)); Q=tuple(range(4))
def bits(x):
    while x:
        z=x&-x;yield z.bit_length()-1;x-=z
def star(b):
    return tuple(sum(1<<j for j in Q if i!=j and
               b>>E.index(tuple(sorted((i,j))))&1) for i in Q)
def add(A,m):
    return tuple(x|(((m>>i)&1)<<len(A)) for i,x in enumerate(A))+(m,)
def path(A):
    def go(v,z,k):
        if k==1:return bool(A[v]&z)
        rest=z&~(A[v]|(1<<v))
        return any(go(w,rest,k-1) for w in bits(A[v]&z))
    return any(go(v,((1<<len(A))-1)^(1<<v),5) for v in range(len(A)))
def rel(m,p):
    return sum(((m>>E.index(tuple(sorted((p[i],p[j])))))&1)<<k for k,(i,j) in enumerate(E))
def catalog(q):
    B={}
    for p in permutations(range(6)):
        if q==4 and abs(p[4]-p[5])!=1:continue
        k=sum(1<<t for t,(i,j) in enumerate(combinations(range(q),2)) if abs(p[i]-p[j])==1)
        v=tuple(sum(1<<i for i in range(q) if abs(p[i]-p[j])==1) for j in range(q,6))
        B.setdefault(k,set()).add(v)
    return B
cat={q:catalog(q) for q in (4,5)}
@lru_cache(None)
def subsets(n,q):
    return [(I,tuple(combinations(I,2))) for I in combinations(range(n),q)]
def patterns(A,q):
    for I,es in subsets(len(A),q):
        k=sum(((A[i]>>j)&1)<<t for t,(i,j) in enumerate(es))
        if k in cat[q]:yield I,cat[q][k]
@lru_cache(None)
def coord(n,j):
    h=1<<j
    return (((1<<(1<<n))-1)//((1<<h)+1))<<h
@lru_cache(maxsize=24000)
def cube(n,I,m):
    a=(1<<(1<<n))-1
    for t,i in enumerate(I):a &= coord(n,i) if m>>t&1 else ~coord(n,i)
    return a
def exts(A):
    n=len(A);ok=((1<<(1<<n))-1)&~cube(n,Q,0)
    for I,B in patterns(A,5):
        for m, in B:ok &= ~cube(n,I,m)
    return ok
def model(A,req):
    n=len(A);named=(1<<n)-1;ok=exts(A)
    typ={m:ok for m in bits(ok)}
    for I,B in patterns(A,4):
        groups={}
        for x,y in B:groups[x]=groups.get(x,0)|cube(n,I,y)
        for x,bad in groups.items():
            if bad&ok:
                for m in bits(cube(n,I,x)&ok):typ[m]&=~bad
    nb={i:a|(1<<i)|((ok&coord(n,i))<<n) for i,a in enumerate(A)}
    nb.update({n+m:m|((t|(1<<m))<<n) for m,t in typ.items()})
    full=named|(ok<<n)
    cs=list(combinations_with_replacement(range(n),3));ix={c:k for k,c in enumerate(cs)}
    lists=[tuple(bits(a|(1<<i))) for i,a in enumerate(A)]
    mv=[tuple({ix[tuple(sorted(t))] for t in product(*(lists[i] for i in c))}) for c in cs]
    T=[full&~(nb[i]|nb[j]|nb[k]) for i,j,k in cs]
    rnd=0
    while True:
        if 0 in T:return False,("empty opening",rnd)
        if any(not T[ix[c]]>>r&1 for c,r in req):return False,("lost required",rnd)
        cache={}
        for s in set(T):
            z=0
            for v in bits(s):z|=nb[v]
            cache[s]=z
        reach=[cache[s] for s in T];U=[]
        for s,ds in zip(T,mv):
            for d in ds:
                s &= reach[d]
                if not s:break
            U.append(s)
        if T==U:break
        T=U;rnd+=1
    opts=[]
    for c,r in req:
        for d in mv[ix[c]]:
            s=nb[r]&T[d]
            if not s&named:opts.append((s.bit_count(),cs[d],s))
    for c,s in zip(cs,T):
        if not s&named:opts.append((s.bit_count(),c,s))
    if not opts:return None,("no forced new vertex",rnd)
    _,c,s=min(opts)
    return (c,list(bits(s>>n))),None
start=time.monotonic()
for b,i in [(7,1),(15,0),(31,0),(63,0)]:
    A=star(b);aut=[p for p in permutations(Q) if p[i]==i and rel(b,p)==b]
    vac=[tuple(t for t in Q if t!=j) for j in Q]
    for c,d in product(vac,repeat=2):
        assert any(all(x==y or A[x]>>y&1 for x,y in zip(c,t)) for t in permutations(d))
    req=tuple((vac[j],4+j) for j in Q)
    counts=Counter();leaves=Counter();roots=[]
    def dfs(B,R):
        n=len(B);counts[n]+=1
        if n>14 or time.monotonic()>start+246:
            leaves["cutoff"]+=1
            return False
        br,why=model(B,R)
        if br is False:
            leaves[why]+=1
            return True
        if br is None:
            leaves[why]+=1
            return False
        c,ms=br
        return all(dfs(add(B,m),R+((c,n),)) for m in ms)
    for f in range(64):
        if f!=min(rel(f,p) for p in aut) or any(
            not f>>E.index(tuple(sorted((i,j))))&1 for j in Q if i!=j):continue
        B=A
        for j in Q:B=add(B,(1<<j)|sum(1<<(4+t) for t in range(j) if f>>E.index((t,j))&1))
        if path(B):continue
        roots.append((f,dfs(B,req)))
    print("Q-edge mask",b,"vacancy",i,"(root private mask,closed)",roots,
          "nodes by order",dict(counts),"terminal reasons",dict(leaves),flush=True)
```
