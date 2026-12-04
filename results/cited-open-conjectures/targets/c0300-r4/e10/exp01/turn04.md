```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
from shutil import which
import json
import networkx as nx

start = monotonic()
work = Path(mkdtemp(prefix="sixset-", dir="."))
print("private catalog directory:", str(work), flush=True)
print("optional generators:", {x:which(x) for x in ("plantri","geng","nauty-geng")}, flush=True)

def clock():
    if monotonic()-start > 278:
        raise TimeoutError

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def rows(G):
    return tuple(sum(1<<j for j in G[i]) for i in range(len(G)))

def graph(A):
    G = nx.empty_graph(len(A))
    G.add_edges_from((i,j) for i,x in enumerate(A) for j in bits(x) if i<j)
    return G

def oracle(A):
    @lru_cache(None)
    def f(m):
        if not m: return 0
        z = m & -m
        return max(f(m^z),1+f((m^z)&~A[z.bit_length()-1]))
    return f

# The order-21 results imply that *every* independent triple in a
# witness S has three disjoint four-vertex closed neighborhoods.
# Check the resulting restriction on G[S] independently on the atlas.
six = Counter()
for G in nx.graph_atlas_g():
    if len(G)!=6 or max(dict(G.degree()).values())>3 or any(nx.triangles(G).values()):
        continue
    if all(len(set().union(*(set(G[i]) for i in T)))==sum(G.degree[i] for i in T)
           for T in combinations(G,3) if G.subgraph(T).number_of_edges()==0):
        six[tuple(sorted(d for _,d in G.degree()))]+=1
print("possible induced six-set degree sequences:",dict(six),flush=True)

try:
    import pynauty
    def key(A):
        return pynauty.certificate(pynauty.Graph(len(A),adjacency_dict={
            i:list(bits(x)) for i,x in enumerate(A)}))
except ImportError:
    def key(A):
        N=[tuple(bits(x)) for x in A]
        def visit(c):
            while True:
                sig=[(c[i],tuple(sorted(c[j] for j in ns))) for i,ns in enumerate(N)]
                idx={s:k for k,s in enumerate(sorted(set(sig)))}
                nc=tuple(idx[s] for s in sig)
                stable=len(set(c))==len(idx)
                c=nc
                if stable: break
            cells=[[] for _ in idx]
            for i,k in enumerate(c): cells[k].append(i)
            if len(cells)==len(A):
                return tuple(sum(1<<c[j] for j in N[C[0]]) for C in cells)
            C=min((C for C in cells if len(C)>1),key=len)
            return min(visit(c[:i]+(len(cells),)+c[i+1:]) for i in C)
        return visit(tuple(x.bit_count() for x in A))

lo=lambda n:(3*n+7)//8
small={}
for G in nx.graph_atlas_g():
    n=len(G)
    if not n or not nx.is_connected(G) or max(dict(G.degree()).values())>3: continue
    if any(nx.triangles(G).values()) or not nx.check_planarity(G)[0]: continue
    A=rows(G)
    small.setdefault((n,oracle(A)((1<<n)-1)),[]).append(A)

def join(P):
    R,cm=[],[]
    for H in P:
        off=len(R)
        cm.append(((1<<len(H))-1)<<off)
        R.extend(x<<off for x in H)
    return tuple(R),cm

@lru_cache(None)
def parts(n,a,k,smin=1):
    if n==0: return ((),) if a==0 else ()
    if not k or a<lo(n): return ()
    out=[]
    for s in range(smin,n+1):
        if 0<n-s<s: continue
        for b in range(lo(s),min(s,a-lo(n-s))+1):
            tails=parts(n-s,a-b,k-1,s)
            if tails:
                for H in conn(s,b):
                    out.extend((H,)+t for t in tails if not t or len(t[0])!=s or H<=t[0])
    return tuple(out)

@lru_cache(None)
def conn(n,a,include_cubic=False):
    clock()
    if n<=7:
        return tuple(H for H in small.get((n,a),()) if include_cubic or
                     min(x.bit_count() for x in H)<3)
    out,seen=[],set()
    for d in range(1,4 if include_cubic and n%2==0 else 3):
        r=n-d-1
        full=(1<<r)-1
        for b in range(max(lo(r),a-d),min(a-1,r)+1):
            for P in parts(r,b,2*d):
                clock()
                R,cm=join(P)
                deg=[x.bit_count() for x in R]
                if sum(max(0,d-t) for t in deg)>2*d: continue
                need=[sum(1<<i for i,t in enumerate(deg) if d-t>=j) for j in (1,2,3)]
                cap=[sum(1<<i for i,t in enumerate(deg) if 3-t>=j) for j in (1,2,3)]
                L=[sum(1<<i for i in U) for k in range(d-1,3)
                   for U in combinations(bits(cap[0]),k)
                   if k<2 or not R[U[0]]&(1<<U[1])]
                f=oracle(R)
                for links in combinations_with_replacement(L,d):
                    one=two=three=0
                    for x in links:
                        three|=two&x
                        two|=one&x
                        one|=x
                    if any(z&~c or h&~z for z,c,h in zip((one,two,three),cap,need)): continue
                    if any(not m&one for m in cm): continue
                    best=1+b
                    if d==2:
                        best=max(best,2+f(full^one))
                    elif d==3:
                        best=max(best,3+f(full^one),
                                 *(2+f(full^(x|y)) for x,y in combinations(links,2)))
                    if best!=a: continue
                    A=list(R)+[0]*(d+1)
                    for j,x in enumerate(links,r):
                        A[j]=x|(1<<(n-1))
                        A[-1]|=1<<j
                        for i in bits(x): A[i]|=1<<j
                    # Choose a min-degree center with minimum neighbor-degree sum.
                    D=[x.bit_count() for x in A]
                    t=sum(D[i] for i in range(r,n-1))
                    if any(D[i]==d and sum(D[j] for j in bits(A[i]))<t
                           for i in range(n-1)): continue
                    A=tuple(A)
                    h=key(A)
                    if h not in seen:
                        seen.add(h)
                        if nx.check_planarity(graph(A))[0]: out.append(A)
                f.cache_clear()
    return tuple(out)

def antichain(ms):
    ans=[]
    for m in sorted(set(ms),key=lambda x:(x.bit_count(),x)):
        if not any(z&m==z for z in ans): ans.append(m)
    return ans

@lru_cache(None)
def blockers(A):
    # Enumerate the minimal transversals of the exact family of maximum
    # sets projected onto ports. Cofaciality is downward closed, so
    # testing only minimal transversals loses no possible claw.
    n=len(A)
    full=(1<<n)-1
    ports=sum(1<<i for i,x in enumerate(A) if x.bit_count()<3)
    if not ports: return ()
    f=oracle(A)
    a=f(full)
    proj=set()
    def enum(m,p,k):
        if k==0:
            proj.add(p)
            return
        if f(m)<k: return
        z=m&-m
        enum(m^z,p,k)
        enum((m^z)&~A[z.bit_length()-1],p|(z&ports),k-1)
    enum(full,0,a)
    f.cache_clear()
    F=antichain(proj)
    if F[0]==0: return ()
    H=[0]
    for m in F:
        if all(z&m for z in H): continue
        H=antichain(y for z in H for y in
                    ([z] if z&m else [z|(1<<i) for i in bits(m) if z.bit_count()<6]))
        if not H: return ()
    G=graph(A)
    ok=[]
    for h in H:
        if h.bit_count()<=2 and h.bit_count()==1:
            ok.append(h)
            continue
        G.add_edges_from((n,i) for i in bits(h))
        if nx.check_planarity(G)[0]: ok.append(h)
        G.remove_node(n)
    return tuple(ok)

def census(P):
    A,_=join(P)
    B=[]
    off=0
    for H in P:
        B.extend(h<<off for h in blockers(H))
        off+=len(H)
    cap2=sum(1<<i for i,x in enumerate(A) if x.bit_count()<=1)
    cap3=sum(1<<i for i,x in enumerate(A) if not x)
    # All three claws are clean. Each port can occur in at most its
    # residual degree deficit many of their blockers, even across claws.
    for i,x in enumerate(B):
        for j in range(i,len(B)):
            y=B[j]
            if x&y&~cap2: continue
            for z in B[j:]:
                if (x|y)&z&~cap2 or x&y&z&~cap3: continue
                return A,True
    return A,False

# Enumerate all disconnected component profiles with total slack four.
# A cubic component unconnected to the claws is a whole component of
# tight G, so its slack must be zero, even when G is disconnected.
def top(n,a,smin=1):
    if n==0:
        if not a: yield ()
        return
    for s in range(smin,min(19,n)+1):
        if 0<n-s<s: continue
        for b in range(lo(s),min(s,a-lo(n-s))+1):
            for t in top(n-s,a-b,s):
                for H in conn(s,b,8*b==3*s):
                    if not t or len(t[0])!=s or H<=t[0]:
                        yield (H,)+t

try:
    for label,parts_iter in [
            ("disconnected",lambda:top(20,8)),
            ("connected",lambda:((H,) for H in conn(20,8)))]:
        hist=Counter()
        kept=[]
        for P in parts_iter():
            clock()
            A,ok=census(P)
            hist[tuple(map(len,P)),ok]+=1
            if ok: kept.append(A)
        path=work/(label+".json")
        path.write_text(json.dumps(kept,separators=(",",":")))
        print(label,"20-core counts (partition, three compatible blockers):",
              sorted(hist.items()),flush=True)
        print(label,"complete; surviving cores",len(kept),"elapsed",
              round(monotonic()-start,1),flush=True)
except TimeoutError:
    print("Time limit; only branches explicitly marked complete are exhaustive.",flush=True)
```
