```python
from itertools import combinations, product
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def p6(H):
    def grow(v,av,n):
        cand=av&H[v]
        return bool(cand) if n==1 else any(grow(w,av&~(H[v]|1<<w),n-1) for w in bits(cand))
    return any(grow(i,((1<<len(H))-1)^(1<<i),5) for i in range(len(H)))

def add(H,A):
    return tuple(s|((A>>i&1)<<len(H)) for i,s in enumerate(H))+(A,)

def components(H):
    todo=(1<<len(H))-1
    while todo:
        C=q=todo&-todo
        while q:
            b=q&-q
            q^=b
            a=H[b.bit_length()-1]&~C
            C|=a
            q|=a
        yield C
        todo^=C

def hard1(H,C):
    while C.bit_count()>1:
        D={v:(H[v]|1<<v)&C for v in bits(C)}
        v=next((v for v in D if any(w!=v and not D[v]&~D[w] for w in D)),None)
        if v is None:
            return True
        C^=1<<v
    return False

# h is an internal maximum-degree vertex of R; S=R-N_R[h], T=N_R(h).
# Restrict consideration to starts (h,v) with the robber in the unique
# nondismantlable component C of S. Other components are won with h fixed.
# Turn 1: h->y in T and v->w in S. Cover all C-replies from r.
# Turn 2, after a flight to u in T: y->h and w->p in N_S[w],
# covering every possible return from u to C. Other components are harmless.
def trap_model(H,C,d,force=()):
    s=len(H)
    U=(1<<s)-1
    D=[a|1<<v for v,a in enumerate(H)]
    types=[A for A in range(1<<s) if A.bit_count()<d and not p6(add(add(H,A),1<<s))]
    V=IDPool()
    count=lambda A,k: V.id(("count",A,k))
    cnf=[]
    for A in types:
        cnf.append([-count(A,2),count(A,1)])
    def atmost(xs,k):
        if len(xs)>k:
            cnf.extend(CardEnc.atmost(xs,bound=k,vpool=V,encoding=EncType.seqcounter).clauses)
    # Two unary bits per type suffice for the trap: the only distinction is
    # whether an escaping u can be chosen different from the occupied y.
    atmost([count(A,k) for A in types for k in (1,2)],d)
    for i in range(s):
        atmost([count(A,k) for A in types if A>>i&1 for k in (1,2)],d-H[i].bit_count())
    for S in components(H):
        cnf.append([count(A,1) for A in types if A&S])
    for A,k,sign in force:
        cnf.append([sign*count(A,k)])
    for v in bits(C):
        starts=[]
        for r in bits(C&~D[v]):
            start=V.id(("safe",v,r))
            starts.append(start)
            # Special case: a unique safe r, with no T-neighbor. The cop on
            # v pins r while the cop on h approaches via the connected R.
            if C&~D[v]==1<<r:
                cnf.append([-start]+[count(A,1) for A in types if A>>r&1])
            for w in bits(D[v]&C):
                # If r remains in S, all its replies lie in N_C[r].
                # From u in T, w can on reset choose any p in N_S[w].
                escaping=[A for A in types if (A>>r&1) and not (A>>w&1)
                          and all(A&C&~D[p] for p in bits(D[w]&C))]
                for Y in types:
                    if D[r]&C&~(D[w]|Y):
                        continue
                    clauses=[count(A,1+(A==Y)) for A in escaping]
                    cnf.append([-start,-count(Y,1)]+clauses)
        cnf.append(starts)
    with Solver(name="g4",bootstrap_with=cnf) as sol:
        ok=sol.solve()
        if not ok:
            return None
        return {A:max([k for k in (1,2) if count(A,k) in sol.get_model()]+[0]) for A in types}

C4=(10,5,10,5)
required=[15^(1<<i) for i in range(4)]
print("Four-vertex C4 outside h: satisfiable if a specified triple type has fewer than two copies?",
      [trap_model(C4,15,8,[(a,2,-1)]) is not None for a in required])
witness=trap_model(C4,15,8)
assert witness is not None and all(witness[a]==2 for a in required)
print("Forced eight neighbors by their masks on C4:",{a:k for a,k in witness.items() if k})

# With exactly those eight T vertices and d=8, h and all four C4 vertices
# have degree 8. Reapply the same C4 necessity at each of those four roots.
# For v on C4, its four nonneighbors are h, opposite(v), and T_v (two
# vertices missing v). They must induce C4, so T_v is independent.
# For z in T_j, j!=v, measure its forced co-singleton footprint on that C4.
def z_masks(j,v):
    # Bits 0,1,2,3 denote h, opposite(v), and the two members of T_v.
    fixed=1 | (2 if j!=(v+2)%4 else 0)
    return [m for m in required if m&3==fixed]

options={}
for j,v in combinations(range(4),2):
    possible=[]
    for e in range(16):
        rows=[(e>>(2*i))&3 for i in range(2)]
        cols=[((e>>i)&1)|(((e>>(2+i))&1)<<1) for i in range(2)]
        if (all(x in [a>>2 for a in z_masks(j,v)] for x in rows) and
            all(x in [a>>2 for a in z_masks(v,j)] for x in cols)):
            possible.append(e)
    options[j,v]=possible
print("Allowed labeled 2x2 edge blocks between T_j,T_v:",options)
dist=Counter()
for es in product(*options.values()):
    H=list(C4)+[0]*9
    def edge(i,j):
        H[i]|=1<<j
        H[j]|=1<<i
    def idx(j,t):
        return 4+2*j+t
    for j in range(4):
        for t in (0,1):
            z=idx(j,t)
            edge(12,z)
            for i in range(4):
                if i!=j:
                    edge(i,z)
    for (j,v),e in zip(options,es):
        for i,k in product(range(2),repeat=2):
            if (e>>(2*i+k))&1:
                edge(idx(j,i),idx(v,k))
    dist[tuple(sorted(a.bit_count() for a in H)),p6(H)]+=1
print("Necessary R completions by degree sequence and presence of P6:",dist)
assert all(degs==(8,)*13 for degs,_ in dist)

atlas=nx.graph_atlas_g()
for n,d in ((13,7),(13,6),(14,7)):
    s=n-1-d
    out=Counter()
    for graph in atlas:
        if len(graph)!=s:
            continue
        H=tuple(sum(1<<j for j in graph[i]) for i in range(s))
        if p6(H):
            continue
        hard=[C for C in components(H) if hard1(H,C)]
        if not hard:
            continue
        assert len(hard)==1
        C=hard[0]
        ok=trap_model(H,C,d) is not None
        out[C.bit_count(),ok]+=1
    print("order/internal maximum degree:",n,d,
          "S-templates by (hard component size, release-trap SAT):",sorted(out.items()),flush=True)
```
