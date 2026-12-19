```python
from collections import Counter, defaultdict
from itertools import combinations
from pysat.solvers import Minisat22

words = [
    "065 076 017 167 126 236 346 486 458 568",
    "065 076 017 167 126 286 258 235 345 568",
    "065 076 017 167 136 123 386 358 345 568",
    "065 076 017 167 146 134 123 486 458 568",
]

def disk(word):
    faces = []
    for i in range(3):
        j = (i+1)%3
        M = [0,1+i,4+i,7+4*i,4+j,1+j,8+4*i,9+4*i,10+4*i]
        faces.extend(tuple(M[int(v)] for v in f) for f in word.split())
    incidence = defaultdict(list)
    for f,tri in enumerate(faces):
        for e in combinations(tri,2):
            incidence[tuple(sorted(e))].append(f)
    E = sorted(incidence)
    D = [tuple(incidence[e]) if len(incidence[e])==2
         else (incidence[e][0],30) for e in E]
    assert len(E)==48 and len(faces)==30 and sum(30 in a for a in D)==6
    return E,D

def rotate(v):
    if v==0: return 0
    if v<=3: return 1+v%3
    if v<=6: return 4+(v-3)%3
    return 7+(v-7+4)%12

def targets(E,equal):
    out = []
    for t in range(19):
        U = sorted(a^b^t for a,b in E if t in (a,b))
        for keep in combinations(U,3):
            if len(set(keep)&{1,2,3}) < (2 if equal else 3):
                continue
            orb = [(t,keep)]
            for _ in range(2):
                v,K = orb[-1]
                orb.append((rotate(v),tuple(sorted(map(rotate,K)))))
            if orb[0]==min(orb):
                out.append((t,keep,len(set(orb))))
    return out

def minimal_cuts(E,D,t,keep):
    # Contract all mandatory dual edges. The remaining minimal connector is
    # precisely an inclusion-minimal Steiner tree on the components and root.
    parent = list(range(31))
    def find(v):
        while parent[v]!=v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v
    forced = 0
    terminals = {30}
    for i,(a,b) in enumerate(E):
        if t in (a,b) and (a^b^t) not in keep:
            u,v = D[i]
            assert find(u)!=find(v)
            parent[find(u)] = find(v)
            terminals.add(u)
            forced |= 1<<i
    root = find(30)
    terms = tuple(sorted({find(v) for v in terminals}-{root}))
    adj = [[] for _ in parent]
    for i,(a,b) in enumerate(E):
        if t in (a,b): continue
        u,v = map(find,D[i])
        if u!=v:
            adj[u].append((v,1<<v,1<<i))
            adj[v].append((u,1<<u,1<<i))
    def connect(j,tree,cut):
        if j==len(terms):
            yield cut
            return
        start = terms[j]
        if tree>>start&1:
            yield from connect(j+1,tree,cut)
            return
        def extend(u,path,mask):
            for v,b,e in adj[u]:
                if tree&b:
                    yield from connect(j+1,tree|path,mask|e)
                elif not path&b:
                    yield from extend(v,path|b,mask|e)
        yield from extend(start,1<<start,cut)
    return forced,connect(0,1<<root,forced)

def witness(E,cut):
    N = [[] for _ in range(19)]
    for i,(u,v) in enumerate(E):
        if not cut>>i&1:
            N[u].append(v)
            N[v].append(u)
    cols = range(4)
    pairs = tuple(combinations(cols,2))
    def x(v,c): return 1+4*v+c
    F = [[x(0,0)]]
    for v,U in enumerate(N):
        F.append([x(v,c) for c in cols])
        F.extend([-x(v,a),-x(v,b)] for a,b in pairs)
        if len(U) in (2,3):
            F.extend([-x(a,c),-x(b,c)] for a,b in combinations(U,2) for c in cols)
        elif len(U)>3:
            F.extend([x(u,c) for u in U for c in ab] for ab in pairs)
    with Minisat22(bootstrap_with=F) as s:
        if not s.solve(): return None
        M = set(s.get_model())
    C = [next(c for c in cols if x(v,c) in M) for v in range(19)]
    assert all(len({C[u] for u in U})>=min(len(U),3) for U in N)
    return C

for h,word in enumerate(words,1):
    E,D = disk(word)
    total = Counter()
    for t,K,mult in targets(E,h!=1):
        forced,cuts = minimal_cuts(E,D,t,K)
        hist = Counter()
        best,shortest = 49,[]
        for cut in cuts:
            n = cut.bit_count()
            hist[n] += 1
            if n<best:
                best,shortest = n,[cut]
            elif n==best:
                shortest.append(cut)
        assert hist and len(set(shortest))==len(shortest)
        for cut in shortest:
            if witness(E,cut) is None:
                print("SHORTEST HIT",h,t,K,[e for i,e in enumerate(E) if cut>>i&1],flush=True)
                raise SystemExit
        mandatory_ok = witness(E,forced) is not None
        print("ORBIT",h,t,K,"mult",mult,"mandatory_SAT",mandatory_ok,
              "minimal_total",sum(hist.values()),"size_range",(best,max(hist)),
              "shortest_all_SAT",len(shortest),flush=True)
        for k,v in (("targets",1),("mandatory_SAT",int(mandatory_ok)),
                    ("minimal",sum(hist.values())),("shortest_SAT",len(shortest))):
            total[k] += v*mult
    print("DISK",h,dict(total),flush=True)
```
