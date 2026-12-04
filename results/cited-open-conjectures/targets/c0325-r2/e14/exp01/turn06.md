```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
import networkx as nx

def bits(x):
    while x:
        a=x&-x
        yield a.bit_length()-1
        x-=a

def flats(n,T):
    return tuple(T)+tuple(p for i,j in combinations(range(n),2)
        if not any((p&t)==p for t in T)
        for p in ()) if False else tuple(T)+tuple(
        p for i,j in combinations(range(n),2)
        for p in [(1<<i)|(1<<j)] if not any((p&t)==p for t in T))

def sweep(k):
    m=11-k
    goal=tuple(reversed(range(m)))
    slack=35-(k-1)-k*m
    @lru_cache(None)
    def moves(p):
        z=[]
        for c in range(1,1<<(m-1)):
            if any(c>>i&1 and p[i]>p[i+1] for i in range(m-1)): continue
            q=list(p); G=[]; i=0
            while i<m:
                j=i
                while j+1<m and c>>j&1: j+=1
                if j>i:
                    G.append(sum(1<<u for u in p[i:j+1]))
                    q[i:j+1]=p[i:j+1][::-1]
                i=j+1
            g=tuple(sorted(G)); mx=max(t.bit_count() for t in g)
            if mx<k: z.append((tuple(q),g,1,0))
            if len(g)==1 and mx<=k and mx-1<=slack: z.append((tuple(q),g,0,mx-1))
        return z
    @lru_cache(None)
    def ok(p,d,s):
        return p==goal or any(u<=d and v<=s and ok(q,d-u,s-v) for q,g,u,v in moves(p))
    raw=set()
    def visit(p,d,s,G,T):
        if p==goal:
            G=sorted(G)
            raw.add(tuple(sorted(T+(((1<<k)-1)<<m,)+tuple(
                t|(1<<(m+i)) for i,g in enumerate(G) for t in g))))
            return
        for q,g,u,v in moves(p):
            if (not G and not u) or u>d or v>s or not ok(q,d-u,s-v): continue
            visit(q,d-u,s-v,G+((g,) if u else ()),T+(g if not u and v>=2 else ()))
    visit(tuple(range(m)),k,slack,(),())
    buckets=defaultdict(list)
    for T in sorted(raw):
        g=nx.Graph()
        for i in range(11): g.add_node(i,kind=0)
        for j,t in enumerate(T,11):
            g.add_node(j,kind=t.bit_count())
            g.add_edges_from((i,j) for i in bits(t))
        sig=(tuple(sorted(t.bit_count() for t in T)),tuple(sorted(
             tuple(sorted(t.bit_count() for t in T if t>>i&1)) for i in range(11))))
        if not any(nx.is_isomorphic(g,h,node_match=lambda a,b:a["kind"]==b["kind"])
                   for h in buckets[sig]):
            buckets[sig].append(g)
            yield T

redTs=[(7,508),(13,250,259),(71,248,268,274,289),(252,259),(252,262),
       (252,262,265),(252,263),(259,508),(508,)]

def redcases(T):
    A=flats(9,T)
    F=tuple(sorted((t for t in A if not t&256), key=lambda t:(-t.bit_count(),t)))
    def gr(i,G,U):
        if len(G)+len(F)-i<11: return
        if i==len(F):
            yield G
            return
        f=F[i]
        for j,u in enumerate(U):
            if not f&u:
                yield from gr(i+1,G[:j]+[G[j]+(f,)]+G[j+1:],U[:j]+[u|f]+U[j+1:])
        if len(G)<11: yield from gr(i+1,G+[(f,)],U+[f])
    fs=set(T)
    Auts=[]
    for p in permutations(range(8)):
        p=p+(8,)
        def pm(t): return sum(1<<p[i] for i in bits(t))
        if {pm(t) for t in T}==fs:
            Auts.append({f:pm(f) for f in F})
    seen=set()
    for G in gr(0,[],[]):
        H=tuple(g for g in G if len(g)>1)
        key=min(tuple(sorted(tuple(sorted(a[f] for f in g)) for g in H)) for a in Auts)
        if key not in seen:
            seen.add(key)
            yield tuple(G)

def M(n,T):
    return n*(n-1)//2-sum(k*(k-1)//2+k-3 for t in T if (k:=t.bit_count())>=3)

def formula(T,G,V):
    # x[p,j]: red witness group p is carried by blue line j.
    # y[t,r]: projective blue crossing t lies on red line r, or on h (r=8).
    # Sharing a mark at two crossings on the same blue line is forbidden.
    n=11
    H=flats(n,V)
    U=[sum(g) for g in G]  # red masks in each group are disjoint
    deg=[sum(t>>j&1 for t in H) for j in range(n)]
    m0=M(9,T)
    gain=[9-sum(f.bit_count()+1 for f in g) for g in G]
    if min(m0+c for c in gain)<3: return
    if 2*(sum(t.bit_count()-1 for t in H))>m0+sum(gain)-3: return
    pool=IDPool()
    x=[[pool.id() for j in range(n)] for p in range(n)]
    y=[[pool.id() for r in range(9)] for t in H]
    cnf=[]
    def amo(v):
        cnf.extend([-a,-b] for a,b in combinations(v,2))
    def one(v):
        cnf.append(v); amo(v)
    for row in x: one(row)
    for col in zip(*x): one(list(col))
    for row in y: one(row)
    for r in range(8): cnf.append([row[r] for row in y])
    for j in range(n):
        inc=[i for i,t in enumerate(H) if t>>j&1]
        for r in range(9): amo([y[i][r] for i in inc])
        for p,u in enumerate(U):
            if deg[j]+u.bit_count()>9:
                cnf.append([-x[p][j]])
            else:
                for r in bits(u):
                    cnf.extend([-x[p][j],-y[i][r]] for i in inc)
    # Melchior after adjoining one marked line to the nonpencil blues.
    # If two distinct marked blue flats contain a common blue, the AMO
    # already prevents simultaneously selecting them.
    lim=M(n,V)+n-3
    for r in range(9):
        def bad(i,used,c,sel):
            for j in range(i,len(H)):
                t=H[j]
                if t&used: continue
                w=t.bit_count()+1
                if c+w>lim:
                    if all(c+w-(H[a].bit_count()+1)<=lim for a in sel):
                        cnf.append([-y[a][r] for a in sel+[j]])
                else:
                    bad(j+1,used|t,c+w,sel+[j])
        bad(0,0,0,[])
    return cnf,x,y,H

start=monotonic()
blue={k:list(sweep(k)) for k in range(4,8)}
R=[(T,G) for T in redTs for G in redcases(T)]
assert len(R)==22 and [len(blue[k]) for k in blue]==[6,15,12,9]
print("22 decorated red cases x 42 projective blue cases",round(monotonic()-start,1),flush=True)
for k,vs in blue.items():
    count=Counter(); sat_examples=[]
    for ri,(T,G) in enumerate(R):
        for vi,V in enumerate(vs):
            f=formula(T,G,V)
            if f is None: count["Melchior"]+=1; continue
            cnf,x,y,H=f
            with Solver(name="cadical195",bootstrap_with=cnf) as solver:
                solver.conf_budget(3000)
                status=solver.solve_limited()
                count[str(status)]+=1
                if status:
                    sat_examples.append((ri,vi))
    print("largest blue pencil",k,dict(count),"SAT pairs",sat_examples[:20],
          "elapsed",round(monotonic()-start,1),flush=True)
```
