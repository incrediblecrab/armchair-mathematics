```python
from collections import Counter
from functools import lru_cache
from itertools import product
from fractions import Fraction
import networkx as nx

def core(t):
    E = [(0,1)]
    for i in range(t):
        u,v,x,y,z = range(3*i,3*i+5)
        E.extend([(u,x),(x,y),(x,z),(v,y),(v,z)])
    E.append((3*t,3*t+1))
    return E

def cycles(E):
    n = 1+max(max(e) for e in E)
    adj = [[] for _ in range(n)]
    for j,(u,v) in enumerate(E):
        adj[u].append((v,1<<j))
        adj[v].append((u,1<<j))
    out = set()
    for s in range(n):
        def walk(v,seen,edges):
            for w,h in adj[v]:
                if w == s and seen.bit_count() >= 3:
                    out.add(edges|h)
                elif w > s and not (seen>>w)&1:
                    walk(w,seen|(1<<w),edges|h)
        walk(s,1<<s,0)
    return sorted(out, key=lambda c:(c.bit_count(),c))

bits = (0,1)
states = list(product(bits,repeat=2))
def inside(e,a,b):
    if e: return int(not (a or b))   # length 2
    return -100 if a and b else 0   # length 1; impossible

@lru_cache(None)
def layer(dp,h):
    p = [(h>>j)&1 for j in range(5)]
    return tuple(max(dp[j]+x+y+z+inside(p[0],u,x)+inside(p[1],x,y)
                     +inside(p[2],x,z)+inside(p[3],v,y)+inside(p[4],v,z)
                     for j,(u,v) in enumerate(states) for x in bits)
                 for y,z in states)

def base_alpha(q,t):
    dp = tuple(u+v+inside(q&1,u,v) for u,v in states)
    q >>= 1
    for _ in range(t):
        dp = layer(dp,q&31)
        q >>= 5
    return max(a+inside(q,u,v) for a,(u,v) in zip(dp,states))

def take(req,e):
    return tuple((c,d-int(bool(c&e))) for c,d in req if d>1 or not c&e)

@lru_cache(120000)
def opt(req):
    if not req: return 0
    # Every feasible solution increments at least one edge of this cycle.
    c,_ = min(req,key=lambda cd:(cd[0].bit_count(),-cd[1]))
    moves = set()
    while c:
        e=c&-c
        moves.add(take(req,e))
        c^=e
    return 1+min(map(opt,moves))

def lengths(q,m,req):
    L=[1+((q>>j)&1) for j in range(m)]
    while req:
        j=next(j for j in range(m) if opt(take(req,1<<j))==opt(req)-1)
        L[j]+=2
        req=take(req,1<<j)
    return tuple(L)

for t in (2,3):
    E=core(t); m=len(E); n=3*t+2
    C=cycles(E)
    assert nx.check_planarity(nx.Graph(E))[0]
    # The canonical k=2 seed has only edge 0 even. Enumerate its cut switches first.
    cuts={1 ^ sum(1<<j for j,(u,v) in enumerate(E) if ((s>>u)^(s>>v))&1)
          for s in range(0,1<<n,2)}
    print("t",t,"vertices",n,"edges",E,"simple cycles",len(C),"cut patterns",len(cuts),flush=True)
    order=sorted(cuts)+[q for q in range(1<<m) if q not in cuts]
    for k in (2,3):
        g=2*k+3
        short=[(c,c.bit_count()) for c in C if c.bit_count()<g]
        hist=Counter(); chist=Counter(); best_ratio=Fraction(0)
        ex=None
        for q in order:
            req=[]
            for c,h in short:
                l=h+(c&q).bit_count()
                if l<g and l%2: req.append((c,(g-l)//2))
            req=tuple(req)
            D=opt(req)
            N0=n+q.bit_count(); A0=base_alpha(q,t)
            N=N0+2*D; A=A0+D
            margin=k*N-(2*k+1)*A
            hist[margin]+=1
            if q in cuts: chist[margin]+=1
            if N*best_ratio.denominator>A*best_ratio.numerator:
                best_ratio=Fraction(N,A)
                L=lengths(q,m,req)
                og=min((s for c in C if (s:=sum(L[j] for j in range(m) if (c>>j)&1))%2),default=None)
                assert og is None or og>=g
                ex=(q,L,D,N,A,og,margin)
        print("k",k,"patterns",sum(hist.values()),"uniform margin histogram",sorted(hist.items(),reverse=True),
              "cut histogram",sorted(chist.items(),reverse=True),"best N/A",str(best_ratio),
              "example (mask,lengths,D,N,A,odd_girth,margin)",ex,flush=True)
        opt.cache_clear()
```
