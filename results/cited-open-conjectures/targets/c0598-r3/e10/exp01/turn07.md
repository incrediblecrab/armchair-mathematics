```python
from itertools import combinations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Stronger local test: the guard can stay at a even if a has more
# than one outside neighbor. Let x be private to a. With roamer x,
# the robber is in a component Z outside D,N[a],N[x].
# If b hits Z, switch the opposite guard to b. In each remaining
# component W of Z-N[b], a boundary r in Z adjacent to b is complete
# to W (otherwise x-a-b-r-s-u). If no b hits Z, a nonneighbor c
# of a on its shore hitting Z is complete to Z (x-a-b-c-r-s).
# In both cases the roamer may walk to the dominating vertex UNLESS
# W has an exit to N(x) outside N[a,b]. Such an exit gives an induced
# x-y-z with y,z missing a,b. Every same-shore nonneighbor t of a
# must hit {y,z}, otherwise t-b-a-x-y-z. Thus when a has no same-
# shore neighbors this escape P3 is NECESSARY (the all-B-missing Z
# is hit by some c, since D dominates). This does not use a cop move
# along an optional edge on a partial graph.
#
# For shore size p>=3 opposite q=cap-2, a clean a wins by Turn 5:
# it has <=1 same-shore neighbor and a nonneighbor. Otherwise every
# a has exactly two outside neighbors, one designated private x_a
# and one extra; there are no internal shore edges. The extras group
# this shore into blocks. For a in a block of size s among k blocks,
# covering the other p-1 colors without hitting a requires at least
# (s-1)+(k-1) outside vertices. Indeed each blockmate now needs its
# own private rep. Only two vertices y,z are available.
def partitions(n,lo=1):
    if not n:
        yield ()
    for i in range(lo,n+1):
        for t in partitions(n-i,i):
            yield (i,)+t

for p in range(3,10):
    print("q=cap-2, shore",p,"necessary block partitions",
          [v for v in partitions(p) if max(v)+len(v)-2<=2])

# p=4 leaves just 2+2. For a in the first block, {y,z} MUST be
# {x_partner,extra_second}. Applying this to each partner, the two
# private reps must be nonadjacent endpoints with extra_second as
# middle. Likewise with blocks reversed. Search ALL remaining edges
# and anchor masks symbolically, including all edges on the B shore.
end=monotonic()+272
def solve(q,seconds):
    p=4; d=p+q; n=24; cap=q+2
    A=range(p); B=range(p,d); O=range(d,n); X=range(2*d,n)
    e,f=2*d,2*d+1
    assert f<n
    E={z:k+1 for k,z in enumerate(combinations(range(n),2))}
    top=len(E); fixed={}; C=[]
    def edge(i,j): return E[min(i,j),max(i,j)]
    def fix(i,j,val):
        v=edge(i,j)
        assert v not in fixed or fixed[v]==val
        fixed[v]=val
    for i,j in combinations(A,2): fix(i,j,False)
    for a,b in product(A,B): fix(a,b,True)
    for a in range(d):
        for t in range(d,2*d): fix(a,t,t==d+a)
    for a,t in product(A,X): fix(a,t,t==(e if a<2 else f))
    for a in A: fix(d+a,f if a<2 else e,True)
    fix(d,d+1,False); fix(d+2,d+3,False)
    C.extend([v if val else -v] for v,val in fixed.items())
    def new():
        nonlocal top
        top+=1
        return top
    def add(lits):
        out=[]
        for v in lits:
            if abs(v) in fixed:
                if fixed[abs(v)]==(v>0): return
            else: out.append(v)
        C.append(out)
    for t in X: add([edge(a,t) for a in range(d)])
    for i in range(n):
        es=[edge(i,j) for j in range(n) if i!=j]
        free=[v for v in es if v not in fixed]
        k=cap-sum(fixed.get(v,False) for v in es)
        if k<0: return 'degree',0,0
        if k<len(free):
            card=CardEnc.atmost(free,k,top_id=top,encoding=EncType.seqcounter)
            top=card.nv; C.extend(card.clauses)
    # Sort B rows lexicographically on the extra columns, permuting their
    # private reps simultaneously. No assumption on their internal graph.
    for i in range(p,d-1):
        prefix=None
        for t in X:
            x,y=edge(i,t),edge(i+1,t)
            guard=[] if prefix is None else [-prefix]
            C.append(guard+[-x,y])
            u=new()
            C.extend((guard+[x,y,u],guard+[-x,-y,u]))
            prefix=u
    # Preload every induced-P6 blocking clause with <=1 unknown path edge.
    # Forbidden chords must be absent in any violating completion.
    cuts=set()
    def seed(P,cost,ls):
        if len(P)==6:
            if P[0]<P[-1]: cuts.add(tuple(sorted(ls)))
            return
        for v in range(n):
            if v in P: continue
            z=edge(P[-1],v); val=fixed.get(z)
            if val is False or (val is None and cost): continue
            ch=[edge(u,v) for u in P[:-1]]
            if any(fixed.get(t) is True for t in ch): continue
            seed(P+[v],cost+(val is None),
                 ls+([-z] if val is None else [])+[t for t in ch if t not in fixed])
    for i in range(n): seed([i],0,[])
    C.extend(cuts)
    # K for roamer placement and robber. For a move to h, T[h,r]
    # requires a reply to EVERY choice of the new cross-pair. Unknown
    # guard threats and roamer moves are conditioned on actual edge bits.
    K={(h,r):new() for h in range(n) for r in O}
    T={(h,r):new() for h in range(n) for r in O}
    for h in range(n):
        C.append([K[h,r] for r in O])
        for r in O:
            add([-K[h,r]]+([] if h==r else [-edge(h,r)]))
            replies={}
            for s in O:
                if s!=r and fixed.get(edge(r,s)) is False: continue
                if s==r or fixed.get(edge(r,s)) is True: w=K[h,s]
                else:
                    w=new()
                    C.extend(([-w,K[h,s]],[-w,edge(r,s)]))
                for b in B:
                    threat=edge(b,s)
                    if fixed.get(threat) is True: continue
                    if threat in fixed: replies[b,s]=w
                    else:
                        v=new(); replies[b,s]=v
                        C.extend(([-v,w],[-v,-threat]))
            for a,b in product(A,B):
                C.append([-T[h,r]]+[w for (bb,s),w in replies.items()
                                    if b==bb and not fixed[edge(a,s)]])
            for g in range(n):
                add([-K[g,r],T[h,r]]+([] if g==h else [-edge(g,h)]))
    print("root",(p,q),"vars",top,"clauses",len(C),"preloaded P6 cuts",len(cuts),flush=True)
    visits=0
    with Solver(name='g4',bootstrap_with=C) as S:
        stop=min(end,monotonic()+seconds)
        while monotonic()<stop:
            S.conf_budget(3000)
            ok=S.solve_limited()
            if ok is None: continue
            if not ok: return 'UNSAT',visits,len(cuts)
            pos={v for v in S.get_model() if v>0}
            adj=[0]*n
            for (i,j),v in E.items():
                if v in pos:
                    adj[i]|=1<<j; adj[j]|=1<<i
            visits+=1; batch=set()
            def walk(P,can):
                if len(P)==6:
                    if P[0]<P[-1]:
                        batch.add(tuple(sorted((1 if j-i>1 else -1)*edge(P[i],P[j])
                              for i,j in combinations(range(6),2) if edge(P[i],P[j]) not in fixed)))
                    return
                nbr=adj[P[-1]]; moves=can&nbr
                while moves and len(batch)<350:
                    t=moves&-moves; moves-=t
                    walk(P+[t.bit_length()-1],can&~nbr)
            for i in range(n):
                walk([i],((1<<n)-1)^(1<<i))
                if len(batch)>=350: break
            if not batch:
                print("P6-free restricted survivor ONLY; adjacency",adj,flush=True)
                return 'restricted survivor',visits,len(cuts)
            assert not (batch&cuts)
            for c in batch: S.add_clause(c)
            cuts.update(batch)
    return 'budget',visits,len(cuts)
for q,secs in ((6,90),(5,125),(7,45)):
    print("cap",q+2,"sides",(4,q),solve(q,secs),flush=True)
```
