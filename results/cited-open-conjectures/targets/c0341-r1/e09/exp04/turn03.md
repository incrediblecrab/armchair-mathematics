```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import random, time
from pysat.solvers import Solver

start=time.monotonic()
rng=random.Random(310726)
def edge(a,b): return (a,b) if a<b else (b,a)
def bits(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m^=t

core=sorted({edge(i,(i+1)%6) for i in range(6)} |
            {edge(i,p) for i in range(6) for p in (6,7)})
mid={e:8+i for i,e in enumerate(core)}
edges={edge(v,mid[e]) for e in core for v in e}
for p in (6,7):
    for i in range(6):
        f=(p,i,(i+1)%6)
        edges.update(combinations(sorted(mid[edge(a,b)] for a,b in combinations(f,2)),2))
E=sorted(edges)
idx={e:i for i,e in enumerate(E)}
ALL=(1<<72)-1
V=(1<<26)-1
N=[0]*26
for u,v in E:
    N[u]|=1<<v; N[v]|=1<<u
C=[]
def dfs(P,m):
    a,b=P[0],P[-1]
    if len(P) in (3,5) and P[1]<b and N[a]>>b&1:
        C.append(m|1<<idx[edge(a,b)])
    if len(P)<5:
        for c in bits(N[b] & ~((1<<(a+1))-1)):
            if c not in P:
                dfs(P+(c,),m|1<<idx[edge(b,c)])
for a in range(26): dfs((a,),0)
assert len(C)==216
by=[[c for c in C if c>>i&1] for i in range(72)]
group=[]
for d in range(6):
    for s in (1,-1):
        for f in (0,1):
            q=[(d+s*i)%6 for i in range(6)]+[6+f,7-f]
            q += [mid[edge(q[a],q[b])] for a,b in core]
            group.append([idx[edge(q[a],q[b])] for a,b in E])
# Byte lookup keeps orbit calculations cheap.
tabs=[]
for p in group:
    rows=[]
    for j in range(9):
        r=[0]*256
        for b in range(1,256):
            r[b]=r[b&(b-1)] | 1<<p[8*j+(b&-b).bit_length()-1]
        rows.append(r)
    tabs.append(rows)
def orbit(m):
    a=m.to_bytes(9,'little')
    return {sum(r[x] for r,x in zip(T,a)) for T in tabs}

def adjacency(m):
    A=[0]*26
    for i in bits(m):
        u,v=E[i]; A[u]|=1<<v; A[v]|=1<<u
    return A

def large_ind(A,limit=40):
    # Enumerate cardinality-12 witnesses, not just maximal independent sets.
    found=[]
    def visit(P,S,k):
        if k==0:
            found.append(S); return
        while P.bit_count()>=k and len(found)<limit:
            b=P&-P; u=b.bit_length()-1; P^=b
            visit(P&~A[u],S|b,k-1)
    visit(V,0,12)
    return found

def critical(A,m):
    @lru_cache(None)
    def alpha(P):
        if not P: return 0
        u=max(bits(P),key=lambda v:(A[v]&P).bit_count())
        if not P&A[u]: return P.bit_count()
        R=P^(1<<u)
        return max(alpha(R),1+alpha(R&~A[u]))
    assert alpha(V)==11
    return sum(1<<i for i in bits(m) if
               alpha(V&~(A[E[i][0]]|A[E[i][1]]))>=10)

pairs=[sum(1<<j for j in p) for p in combinations(range(5),2)]
def universal_coloring(m,A):
    # Within distance two, odd length 3 is forbidden; within odd distance
    # three, even length 2 is forbidden. At a free corridor enforce BOTH
    # overlap inequalities, certifying every eligible choice there at once.
    X=lambda v,j:1+5*v+j
    free=0
    with Solver(name='g3') as S:
        add=S.add_clause
        for v in range(26):
            for j in range(5): add([X(v,c) for c in range(5) if c!=j])
            for t in combinations(range(5),3): add([-X(v,c) for c in t])
        add([X(0,0)]); add([X(0,1)])
        for i,(u,v) in enumerate(E):
            if m>>i&1:
                for c in range(5): add([-X(u,c),-X(v,c)])
                continue
            d2=bool(A[u]&A[v])
            d3=any(A[z]&A[v] for z in bits(A[u]))
            assert not (d2 and d3)
            if not d2 and not d3: free|=1<<i
            if not d3:
                # Endpoint pairs must intersect.
                for t in combinations(range(5),2):
                    add([-X(u,t[0]),-X(u,t[1]),X(v,t[0]),X(v,t[1])])
            if not d2:
                for c,d in combinations(range(5),2):
                    add([-X(u,c),-X(u,d),-X(v,c),-X(v,d)])
        if not S.solve(): return free,None
        pos=set(S.get_model())
        P=[sum(1<<c for c in range(5) if X(v,c) in pos) for v in range(26)]
        assert all(t in pairs for t in P)
        for i,(u,v) in enumerate(E):
            h=(P[u]&P[v]).bit_count()
            if m>>i&1: assert h==0
            else:
                if not A[u]&A[v]: assert h<=1
                if not any(A[z]&A[v] for z in bits(A[u])): assert h>=1
        return free,P

W_cache=set()
block_cache=set()
types=Counter(); orbit_sizes=Counter()
representatives={}; missed=[]
trials=solutions=0
exhausted=False
with Solver(name='g4',bootstrap_with=[[-i-1 for i in bits(c)] for c in C]) as S:
    # Search only lexicographically maximal masks in their group orbits.
    aux=72
    for p in group[1:]:
        pref=0
        for j in reversed(range(72)):
            a,b=j+1,p[j]+1
            if a==b: continue
            h=[-pref] if pref else []
            S.add_clause(h+[a,-b])
            aux+=1
            S.add_clause(h+[a,b,aux])
            S.add_clause(h+[-a,-b,aux])
            pref=aux
    while time.monotonic()-start<261:
        S.conf_budget(30000)
        res=S.solve_limited()
        if res is None: continue
        if not res:
            exhausted=True; break
        trials+=1
        q=sum(1<<(j-1) for j in S.get_model() if 1<=j<=72)
        todo=list(bits(ALL^q)); rng.shuffle(todo)
        for i in todo:
            t=q|1<<i
            if all(t&c!=c for c in by[i]): q=t
        A=adjacency(q)
        witnesses=large_ind(A)
        if witnesses:
            ws=set()
            for T in witnesses:
                w=sum(1<<idx[(a,b)] for a,b in combinations(bits(T),2) if (a,b) in idx)
                if w not in W_cache: ws.add(w)
            assert ws
            for w in sorted(ws,key=int.bit_count)[:12]:
                for z in orbit(w)-W_cache:
                    S.add_clause([i+1 for i in bits(z)])
                    W_cache.add(z)
        else:
            O=orbit(q)
            assert not (O & block_cache)
            for z in O:
                S.add_clause([i+1 for i in bits(ALL^z)])
            block_cache.update(O)
            m=min(O); A=adjacency(m)
            K=critical(A,m)
            free,col=universal_coloring(m,A)
            t=(m.bit_count(),K.bit_count(),free.bit_count(),col is not None)
            types[t]+=1
            representatives.setdefault(t,(f"{m:018x}",f"{K:018x}"))
            orbit_sizes[len(O)]+=1
            solutions+=1
            if col is None and len(missed)<20: missed.append(f"{m:018x}")
            if solutions in (1,100,1000,5000):
                print("progress",solutions,"trials",trials,"sec",round(time.monotonic()-start,1),flush=True)
print("exhausted",exhausted,"maximal classes",solutions,"labeled",len(block_cache),
      "trials",trials,"positive cuts",len(W_cache),"elapsed",round(time.monotonic()-start,1))
print("orbit sizes",dict(orbit_sizes))
print("unit edges, mandatory edges, ambiguous corridors, universal coloring : count ; sample mask, mandatory mask")
for t,n in sorted(types.items()): print(t,n,representatives[t])
print("unresolved maximal masks",missed)
```
