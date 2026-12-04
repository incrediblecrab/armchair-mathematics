```python
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import combinations
from time import monotonic
import networkx as nx
from pysat.solvers import Minisat22

words = [
    "065 076 017 167 126 236 346 486 458 568",
    "065 076 017 167 126 286 258 235 345 568",
    "065 076 017 167 136 123 386 358 345 568",
    "065 076 017 167 146 134 123 486 458 568",
    "065 076 017 187 128 278 237 347 457 567",
    "065 076 017 187 128 278 257 235 345 567",
    "065 076 017 187 138 123 378 357 345 567",
    "065 076 017 187 148 134 123 478 457 567",
]
def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

def disk(w):
    F = []
    for i in range(3):
        j = (i+1)%3
        M = [0,1+i,4+i,7+4*i,4+j,1+j,8+4*i,9+4*i,10+4*i]
        F += [tuple(M[int(v)] for v in f) for f in w.split()]
    inc = defaultdict(list)
    for f,T in enumerate(F):
        for e in combinations(T,2):
            inc[tuple(sorted(e))].append(f)
    E = sorted(inc)
    D = [inc[e] if len(inc[e])==2 else inc[e]+[30] for e in E]
    assert len(E)==48 and len(F)==30 and sum(30 in a for a in D)==6
    return F,E,D

# An isomorphism of bounded-triangle incidence preserving the hub and set of
# middles also preserves the boundary and the admissible rooted dual trees.
Gs = []
classes = {}
for h,w in enumerate(words):
    F,E,D = disk(w)
    G = nx.Graph()
    for v in range(19):
        G.add_node(v,k=0 if v==0 else 1 if v<=3 else 2)
    for f,T in enumerate(F,19):
        G.add_node(f,k=3)
        G.add_edges_from((f,u) for u in T)
    for r in classes:
        iso = nx.algorithms.isomorphism.GraphMatcher(
            G,Gs[r],node_match=lambda a,b:a["k"]==b["k"])
        if iso.is_isomorphic():
            classes[r].append(h)
            break
    else:
        classes[h] = [h]
    Gs.append(G)
print("MARKED DISK CLASSES (one-based)",[[h+1 for h in hs] for hs in classes.values()],flush=True)

def rotate(v):
    if not v: return 0
    if v<=3: return 1+v%3
    if v<=6: return 4+(v-3)%3
    return 7+(v-7+4)%12
def targets(E,equal):
    for t in range(19):
        U = sorted(a^b^t for a,b in E if t in (a,b))
        for K in combinations(U,3):
            if len(set(K)&{1,2,3}) < (2 if equal else 3): continue
            orb = [(t,K)]
            for _ in range(2):
                v,J = orb[-1]
                orb.append((rotate(v),tuple(sorted(map(rotate,J)))))
            if orb[0]==min(orb):
                yield t,K,len(set(orb))

def minimal_residues(E,D,t,K):
    par = list(range(31))
    def find(v):
        while par[v]!=v:
            par[v]=par[par[v]]
            v=par[v]
        return v
    terminals={30}
    for e,(u,v) in zip(E,D):
        if t in e and (e[0]^e[1]^t) not in K:
            a,b=find(u),find(v)
            assert a!=b
            par[a]=b
            terminals.add(u)
    root=find(30)
    terms=sorted({find(u) for u in terminals}-{root})
    comp=[0]*31
    for v in range(30): comp[find(v)] |= 1<<v
    adj=[[] for _ in par]
    for e,(u,v) in zip(E,D):
        if t in e: continue
        a,b=find(u),find(v)
        if a!=b:
            adj[a].append(b)
            adj[b].append(a)
    out=set()
    count=0
    def connect(j,tree,removed):
        nonlocal count
        if j==len(terms):
            out.add(((1<<30)-1)^removed)
            count+=1
            return
        a=terms[j]
        if tree>>a&1:
            connect(j+1,tree,removed)
            return
        def extend(u,path,rm):
            for v in adj[u]:
                b=1<<v
                if tree&b:
                    connect(j+1,tree|path,rm)
                elif not path&b:
                    extend(v,path|b,rm|comp[v])
        extend(a,1<<a,removed|comp[a])
    connect(0,1<<root,comp[root])
    return out,count

def or_table(items):
    T=[0]
    for a in items: T.extend([x|a for x in T])
    return T

for h,hs in classes.items():
    begin=monotonic()
    F,E,D=disk(words[h])
    A=[0]*30
    for u,v in D:
        if v<30:
            A[u]|=1<<v
            A[v]|=1<<u
    L,M,H=(or_table(A[i:i+10]) for i in (0,10,20))
    def component(m):
        b=m&-m
        while True:
            c=b|((L[b&1023]|M[(b>>10)&1023]|H[b>>20])&m)
            if c==b: return b
            b=c
    seeds=set()
    trees=0
    numtargets=0
    for t,K,mult in targets(E,h not in (0,4)):
        residues,count=minimal_residues(E,D,t,K)
        trees+=mult*count
        numtargets+=mult
        for m in residues:
            while m:
                c=component(m)
                seeds.add(c)
                m^=c
    print("DISK",h+1,"targets",numtargets,"minimal trees incl rotations",trees,
          "distinct nonempty component seeds over target reps",len(seeds),
          "max faces",max(map(int.bit_count,seeds)),flush=True)

    # Every actual residual tree contains an inclusion-minimal connector.
    # Thus every face-connected block in any residual graph is contained
    # in a seed. Enumerate *all connected subfamilies* of those seeds.
    levels=[set() for _ in range(31)]
    for m in seeds: levels[m.bit_count()].add(m)
    for k in range(30,1,-1):
        nxt=levels[k-1]
        for m in levels[k]:
            for i in bits(m):
                n=m^(1<<i)
                if n not in nxt and component(n)==n: nxt.add(n)
    print("CONNECTED FACE MASKS",h+1,
          {k:len(T) for k,T in enumerate(levels) if T},flush=True)

    # Test the graph formed by the union of each face set's triangle edges,
    # even when the set is not itself a realizable block.
    edge_id={e:i for i,e in enumerate(E)}
    face_edges=[sum(1<<edge_id[tuple(sorted(e))] for e in combinations(T,2)) for T in F]
    EL,EM,EH=(or_table(face_edges[i:i+10]) for i in (0,10,20))
    cp=tuple(combinations(range(4),2))
    def x(v,c): return 1+4*v+c
    base=[[x(0,0)]]
    for v in range(19):
        base.append([x(v,c) for c in range(4)])
        base.extend([-x(v,a),-x(v,b)] for a,b in cp)
    seen=Counter()
    failed=[]
    with Minisat22(bootstrap_with=base) as s:
        @lru_cache(None)
        def gate(U):
            g=77+gate.cache_info().misses
            vs=list(bits(U))
            if len(vs)<=3:
                for a,b in combinations(vs,2):
                    for c in range(4): s.add_clause([-g,-x(a,c),-x(b,c)])
            else:
                for ab in cp: s.add_clause([-g]+[x(v,c) for v in vs for c in ab])
            return g
        for k,T in enumerate(levels):
            for m in T:
                em=EL[m&1023]|EM[(m>>10)&1023]|EH[m>>20]
                N=[0]*19
                for i in bits(em):
                    a,b=E[i]
                    N[a]|=1<<b
                    N[b]|=1<<a
                active=[gate(U) for U in N if U.bit_count()>=2]
                if not s.solve(assumptions=active):
                    failed.append(m)
                    continue
                model=s.get_model()
                cm=[sum(1<<v for v in range(19) if model[x(v,c)-1]>0) for c in range(4)]
                assert all(sum(bool(U&p) for p in cm)>=min(3,U.bit_count()) for U in N)
                seen[k]+=1
    print("CERTIFIED",h+1,"SAT",sum(seen.values()),"UNSAT",len(failed),
          "first failed masks",failed[:10],"seconds",round(monotonic()-begin,2),flush=True)
```
