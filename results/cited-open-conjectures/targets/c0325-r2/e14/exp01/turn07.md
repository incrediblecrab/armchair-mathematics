```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import defaultdict, Counter
import networkx as nx
import numpy as np
from time import monotonic

def bits(x):
    while x:
        v=x&-x
        yield v.bit_length()-1
        x-=v

def flats(n,T):
    return tuple(T)+tuple(p for i,j in combinations(range(n),2)
        for p in [(1<<i)|(1<<j)] if not any((t&p)==p for t in T))

def sweep(k):
    m=11-k; goal=tuple(reversed(range(m))); slack=35-(k-1)-k*m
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
            raw.add(tuple(sorted(T+(((1<<k)-1)<<m,)+tuple(
                t|(1<<(m+i)) for i,g in enumerate(sorted(G)) for t in g))))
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
            g.add_node(j,kind=t.bit_count()); g.add_edges_from((i,j) for i in bits(t))
        sig=tuple(sorted(tuple(sorted(t.bit_count() for t in T if t>>i&1)) for i in range(11)))
        if not any(nx.is_isomorphic(g,h,node_match=lambda a,b:a["kind"]==b["kind"]) for h in buckets[sig]):
            buckets[sig].append(g)
            yield T

def pappus(n,T):
    F=flats(n,T)
    L={(i,j):f for f in F for i in bits(f) for j in bits(f) if i!=j}
    for l,m in combinations(T,2):
        ll=list(bits(l&~m)); mm=list(bits(m&~l))
        for a,b,c in combinations(ll,3):
            for d,e,f in permutations(mm,3):
                x=L[a,e]&L[b,d]; y=L[a,f]&L[c,d]; z=L[b,f]&L[c,e]
                if x and y and z and x!=y and not L[x.bit_length()-1,y.bit_length()-1]&z:
                    return False
    return True

def M(n,T):
    return n*(n-1)//2-sum(k*(k-1)//2+k-3 for t in T if (k:=t.bit_count())>=3)

def blue_marks(V):
    F=flats(11,V); n=len(F)
    J=[s for s in range(1,2048) if s.bit_count()>=3 and not any(s&t==s for t in V)]
    # For every nonpencil B', adjoining the mark costs d+1 for each
    # marked crossing having d>=2 lines in B'. Pencil B' is harmless.
    lim=np.array([M(s.bit_count(),[t&s for t in V])+s.bit_count()-3 for s in J],dtype=np.int16)
    cost=np.asarray([[d+1 if (d:=(s&t).bit_count())>=2 else 0 for s in J] for t in F],dtype=np.int16)
    out=[]; count=0
    def rec(i,u,H,remaining):
        nonlocal count
        count+=1
        T=tuple(f|(2048 if H>>j&1 else 0) for j,f in enumerate(F) if f.bit_count()>=3 or H>>j&1)
        if pappus(12,T):
            out.append((H,u,sum(F[j].bit_count()+1 for j in bits(H))))
        for j in range(i,n):
            if u&F[j]: continue
            rem=remaining-cost[j]
            if rem.min()>=0: rec(j+1,u|F[j],H|(1<<j),rem)
    rec(0,0,0,lim)
    return F,count,out

reds=[(7,508),(13,250,259),(71,248,268,274,289),(252,259),(252,262),(252,262,265),
      (252,263),(259,508),(508,)]
def redbound(T,MB,F):
    # All eleven blues present; each subset S of red+h bounds the sum
    # of the mark weights on S, independently of the group bijection.
    finite=[t for t in flats(9,T) if not t&256]
    lim=[]
    for s in range(512):
        d=s.bit_count()
        cost=sum(c+1 for t in finite if (c:=(s&t).bit_count())>=2)
        lim.append(M(d,[t&s for t in T])+MB+11*d-3-cost)
    Z=sum(t.bit_count()+1 for t in F)
    return [(Z-lim[511^(1<<i)],lim[1<<i]) for i in range(9)],lim,Z

def cover(F,marks,T,V):
    from pysat.solvers import Solver
    from pysat.card import CardEnc,EncType
    from pysat.formula import IDPool
    bounds,lim,Z=redbound(T,M(11,V),F)
    if Z>lim[-1]: return False
    # For this necessary-condition test discard the distinction among
    # red lines with identical scalar bounds. Use SAT prefix ordering
    # within each interchangeable class to avoid 8! identical covers.
    pool=IDPool(); c=[]; vars=[]; types=defaultdict(list)
    for r,(lo,hi) in enumerate(bounds): types[lo,hi,r==8].append(r)
    def amo(L):
        if len(L)<=6: c.extend([[-x,-y] for x,y in combinations(L,2)])
        else: c.extend(CardEnc.atmost(L,1,vpool=pool,encoding=EncType.seqcounter).clauses)
    occurrences=[[] for _ in F]
    for (lo,hi,h),RR in types.items():
        opts=[(H,w) for H,u,w in marks if lo<=w<=hi and (h or H)]
        if len(RR)>len(opts) and not any(H==0 for H,w in opts): return False
        prev=None
        for r in RR:
            row=[pool.id() for _ in opts]
            if not row: return False
            c.append(row); amo(row)
            for x,(H,w) in zip(row,opts):
                for i in bits(H): occurrences[i].append(x)
            if prev is not None:
                # Chosen index in prev <= chosen index in row.
                prefix=[pool.id() for _ in opts]
                for i in range(len(opts)):
                    c.append([-prev[i],prefix[i]])
                    if i:
                        c.extend(([-prefix[i-1],prefix[i]],[-prefix[i],prefix[i-1],prev[i]]))
                    else: c.append([-prefix[i],prev[i]])
                    c.append([-row[i],prefix[i]])
            prev=row
    for occ in occurrences:
        if not occ: return False
        c.append(occ); amo(occ)
    with Solver(name='cadical195',bootstrap_with=c) as solver:
        solver.conf_budget(30000)
        return solver.solve_limited()

start=monotonic()
for k in range(4,8):
    V0=list(sweep(k))
    print("SKELETONS",k,V0,flush=True)
    stats=Counter(); viable=defaultdict(list)
    for vi,V in enumerate(V0):
        if not pappus(11,V):
            stats["blue Pappus rejection"]+=1
            continue
        F,n,marks=blue_marks(V)
        stats["Melchior one-mark patterns"]+=n
        stats["also Pappus"]+=len(marks)
        for ri,T in enumerate(reds):
            ans=cover(F,marks,T,V)
            stats[str(ans)]+=1
            if ans is not False: viable[ri].append((vi,"?" if ans is None else "+"))
    print("k",k,"stats",dict(stats),"blue indices by surviving red skeleton",dict(viable),
          "elapsed",round(monotonic()-start,1),flush=True)
```
