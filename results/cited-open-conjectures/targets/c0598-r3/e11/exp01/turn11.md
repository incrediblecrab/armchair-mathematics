```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# In (Delta,d,s)=(7,7,7) the three nonempty representative cores were
# UNSAT in turn 3. This applies to EVERY transversal of the SAME cover.
# Thus the seven PRIVATE GROUPS are pairwise anticomplete. In particular
# B is P4-free: a B-P4 extends to a P6 using private endpoints.
#
# Collapse each private group to one robber state. Collapse all shared
# vertices with the same B-neighborhood M to one further state. Keep h
# parked; allow the two roamers to use h and B only. This gives the
# robber extra moves, not the cops. Distinct profiles cannot be counted
# as distinct mandatory vertices unless their B masks differ.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def component(g,S):
    f=s=S&-S
    while f:
        z=0
        for v in bits(f):
            z|=g[v]
        f=z&S&~s
        s|=f
    return s

def haspath(g,k):
    def rec(v,S,left):
        z=S&g[v]
        if left==1:
            return bool(z)
        return any(rec(w,S&~g[v],left-1) for w in bits(z))
    return any(rec(v,((1<<len(g))-1)^(1<<v),k-1) for v in range(len(g)))

@lru_cache(None)
def truth(n):
    # Bit m of pos[i] is the i-th binary digit of m.
    N=1<<n
    F=(1<<N)-1
    pos=tuple(F//((1<<(1<<i))+1)<<(1<<i) for i in range(n))
    return F,pos

def extensions(g,variables):
    # Return all neighborhoods of a new vertex creating no induced P6.
    # Delete the new vertex from the path: what remains is P5, P1+P4,
    # or P2+P3, and the vertex joins exactly one end of each component.
    F,pos=truth(len(variables))
    p={v:pos[i] for i,v in enumerate(variables)}
    valid=F
    for I in combinations(range(len(g)),5):
        S=sum(1<<i for i in I)
        deg=[(g[i]&S).bit_count() for i in I]
        if max(deg)>2 or sum(deg) not in (6,8):
            continue
        ends=[]
        rem=S
        while rem:
            K=component(g,rem)
            rem^=K
            E=[i for i in bits(K) if (g[i]&K).bit_count()<=1]
            if len(E)!=(1 if K.bit_count()==1 else 2):
                break
            ends.append(E)
        else:
            if len(ends)==1:
                choices=((v,) for v in ends[0])
            elif len(ends)==2:
                choices=((v,w) for v in ends[0] for w in ends[1])
            else:
                continue
            for A in choices:
                if any(v not in p for v in A):
                    continue
                z=valid
                for i in I:
                    t=p.get(i,0)
                    z &= t if i in A else ~t
                valid^=z
    return valid

def append(g,M):
    return tuple(z|(((M>>i)&1)<<len(g)) for i,z in enumerate(g))+(M,)

def make(cap,B):
    s=len(B)
    assert s==cap==7
    # Base order: private representatives, leaves, h.
    g=tuple(1<<(s+i) for i in range(s))+tuple(
        1<<i | (z<<s) | 1<<(2*s) for i,z in enumerate(B))+(((1<<s)-1)<<s,)
    if haspath(g,6):
        return None
    slots=tuple(cap-2-z.bit_count() for z in B)
    if min(slots)<1 or sum(slots)<9:
        return None
    allowed=extensions(g,tuple(range(14)))
    masks=[]
    touch={}
    mindeg={}
    slack=sum(slots)-9
    for M in range(1,128):
        k=M.bit_count()
        if k<2 or k-1>slack:
            continue
        options=(allowed>>(128*M))&((1<<128)-1)
        options=[P for P in bits(options) if P.bit_count()+k<=cap]
        if not options:
            continue
        masks.append(M)
        touch[M]=0
        for P in options:
            touch[M]|=P
        mindeg[M]=min(P.bit_count()+k for P in options)
    # A private GROUP can meet a shared vertex only if some transversal
    # has the corresponding incidence. Conversely, the union over all
    # possible transversals is an upper bound, never a forced cop edge.
    n=7+len(masks)
    R=[1<<i for i in range(n)]
    for a,M in enumerate(masks,7):
        R[a]|=touch[M]
        for i in bits(touch[M]):
            R[i]|=1<<a
    # Two adjacent shared vertices must give a P6-free induced graph on
    # B,h,z,z'. The degree bound additionally reserves their common edge.
    hbase=tuple(m|128 for m in B)+(127,)
    for a,M in enumerate(masks,7):
        if mindeg[M]>=cap:
            continue
        p=append(hbase,M)
        # The new vertex has selectable neighbors on B and on the first
        # shared vertex (index 8), never on h (index 7).
        valid=extensions(p,tuple(range(7))+(8,))
        for j in range(a+1,n):
            L=masks[j-7]
            if (mindeg[L]<cap and (valid>>(128|L))&1
                    and M.bit_count()+L.bit_count()-2<=slack
                    and all(slots[i]>=2 for i in bits(M&L))):
                R[a]|=1<<j
                R[j]|=1<<a
    return slots,masks,R

def solve(B,model,seconds):
    slots,M,R=model
    n=len(R)
    rows=[1<<i for i in range(7)]+M
    C=list(combinations_with_replacement(range(8),2))
    ix={p:i for i,p in enumerate(C)}
    N=[list(bits(B[i]|1<<i|128)) for i in range(7)]+[list(range(8))]
    moves=[sorted({ix[tuple(sorted((u,v)))] for u in N[x] for v in N[y]}) for x,y in C]
    safe=[sum(1<<r for r,A in enumerate(rows)
              if not A&((1<<x)|(1<<y))) for x,y in C]
    # First compute the greatest kernel with every profile available.
    T=safe[:]
    while True:
        if not all(T):
            return "union-win",()
        spread=[]
        for t in T:
            z=0
            for r in bits(t):
                z|=R[r]
            spread.append(z)
        U=[]
        for i,L in enumerate(moves):
            z=T[i]
            for j in L:
                z&=spread[j]
            U.append(z)
        if T==U:
            break
        T=U
    pool=IDPool()
    with Solver(name="g4") as sol:
        V={m:pool.id() for m in M}
        def bound(L,k):
            if len(L)>k:
                if k==0:
                    for v in L:sol.add_clause([-v])
                else:
                    for c in CardEnc.atmost(L,bound=k,vpool=pool,
                                            encoding=EncType.seqcounter).clauses:
                        sol.add_clause(c)
        bound(list(V.values()),9)
        bound([v for m,v in V.items() for _ in range(m.bit_count()-1)],sum(slots)-9)
        for i in range(7):
            bound([V[m] for m in M if m>>i&1],slots[i])
        X=[{r:pool.id() for r in bits(t)} for t in T]
        for d in X:
            sol.add_clause(list(d.values()))
            for r,w in d.items():
                if r>=7:sol.add_clause([-w,V[rows[r]]])
        reach={}
        for j,d in enumerate(X):
            for r in range(n):
                L=tuple(d[w] for w in bits(R[r]&T[j]))
                if L not in reach:
                    if len(L)==1:reach[L]=L[0]
                    else:
                        v=pool.id()
                        sol.add_clause([-v,*L])
                        reach[L]=v
                for i in moves[j]:  # Undirected cop moves, passes included.
                    if r in X[i]:
                        sol.add_clause([-X[i][r],reach[L]])
        end=monotonic()+seconds
        while monotonic()<end:
            sol.conf_budget(350)
            ok=sol.solve_limited()
            if ok is False:return "capacity-win",()
            if ok:
                pos=set(sol.get_model())
                return "quotient-open",tuple(m for m in M if V[m] in pos)
        return "timeout",()

atlas=[g for g in nx.graph_atlas_g() if len(g)==7]
groups={}
for j,g in enumerate(atlas):
    B=tuple(sum(1<<u for u in g[i]) for i in range(7))
    if not haspath(B,4):
        groups.setdefault(g.number_of_edges(),[]).append((j,B))
start=monotonic()
first=None
open_cases=[]
for e in sorted(groups,reverse=True):
    stats=Counter()
    first_open=None
    for j,B in groups[e]:
        if monotonic()-start>255:
            first=(e,j)
            break
        model=make(7,B)
        if model is None:
            stats["seed/capacity"]+=1
            continue
        status,support=solve(B,model,min(1.4,max(.1,257+start-monotonic())))
        stats[status]+=1
        if status in ("quotient-open","timeout"):
            open_cases.append((j,status))
            if first_open is None:
                first_open=(j,B,support)
    print("leaf edges",e,"atlas cographs",len(groups[e]),"finished",dict(stats),
          "first unresolved (atlas,leaf masks,possible shared support)",first_open,flush=True)
    if first:break
print("first not attempted",first,"unresolved atlas indices/statuses",open_cases,
      "seconds",round(monotonic()-start,1),flush=True)
```
