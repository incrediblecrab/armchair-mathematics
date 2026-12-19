```python
from itertools import combinations
from collections import Counter, defaultdict
from pysat.solvers import Minisat22

sectors = [
    "065 076 017 167 126 236 346 486 458 568",
    "065 076 017 167 126 286 258 235 345 568",
    "065 076 017 167 136 123 386 358 345 568",
    "065 076 017 167 146 134 123 486 458 568",
    "065 076 017 187 128 278 237 347 457 567",
    "065 076 017 187 128 278 257 235 345 567",
    "065 076 017 187 138 123 378 357 345 567",
    "065 076 017 187 148 134 123 478 457 567",
]

def disk(word):
    faces = []
    for i in range(3):
        j = (i+1) % 3
        M = [0,1+i,4+i,7+4*i,4+j,1+j,8+4*i,9+4*i,10+4*i]
        faces += [tuple(M[int(x)] for x in t) for t in word.split()]
    dual = defaultdict(list)
    for f,t in enumerate(faces):
        for u,v in combinations(t,2):
            dual[tuple(sorted((u,v)))].append(f)
    E = sorted(dual)
    D = [dual[e] if len(dual[e]) == 2 else dual[e]+[30] for e in E]
    assert len(E)==48 and len(faces)==30 and sum(30 in d for d in D)==6
    I = [[i for i,e in enumerate(E,1) if v in e] for v in range(19)]
    N = [{a^b^v for i in I[v] for a,b in [E[i-1]]} for v in range(19)]
    return E,D,I,N

def x(v,c): return 4*v+c+1
def act(v): return 77+v
colors = range(4)
cp = list(combinations(colors,2))

def color_cnf(N,distinct):
    F = [[x(v,c)] for c,v in enumerate(distinct)]
    for v,U in enumerate(N):
        F.append([x(v,c) for c in colors])
        F += [[-x(v,a),-x(v,b)] for a,b in cp]
        if len(U) in (2,3):
            F += [[-act(v),-x(i,c),-x(j,c)] for i,j in combinations(U,2) for c in colors]
        elif len(U)>=4:
            F += [[-act(v)]+[x(i,c) for i in U for c in ab] for ab in cp]
    return F

def deletion_cnf(E,D,I,t,keep):
    # Positive i deletes E[i-1]. p(v) requires v to retain its old threshold.
    m = len(E)
    p = lambda v: m+1+v
    F = [[-i if (E[i-1][0]^E[i-1][1]^t) in keep else i] for i in I[t]]
    for v,J in enumerate(I):
        r = min(3,len(J))
        F += [[-p(v)]+[-i for i in L] for L in combinations(J,len(J)-r+1)]
    # Each deleted dual edge points away from the outer face. Unique parents,
    # no nonroot sources, and the cycle cuts below give precisely rooted trees.
    ins,outs = [[] for _ in range(31)],[[] for _ in range(31)]
    arcs = []
    for i,(u,v) in enumerate(D,1):
        a,b = m+20+2*i,m+21+2*i
        F += [[-i,a,b],[-a,i],[-b,i],[-a,-b]]
        for k,f,g in ((a,u,v),(b,v,u)):
            outs[f].append(k); ins[g].append(k); arcs.append((k,f,g))
    F += [[-k] for k in ins[30]]
    for f in range(30):
        F += [[-a,-b] for a,b in combinations(ins[f],2)]
        F += [[-a]+ins[f] for a in outs[f]]
    return F,p,arcs

def rooted(s,arcs,assume=()):
    while s.solve(assumptions=list(assume)):
        M = set(s.get_model())
        parent = {g:(f,k) for k,f,g in arcs if k in M}
        cuts = set()
        for start in parent:
            seen = {}
            ks = []
            u = start
            while u in parent and u not in seen:
                seen[u] = len(ks)
                u,k = parent[u]
                ks.append(k)
            if u in seen:
                cuts.add(tuple(sorted(ks[seen[u]:])))
        if not cuts:
            return M
        for C in cuts:
            s.add_clause([-k for k in C])
    return None

def core(s,vs):
    A = [act(v) for v in sorted(vs)]
    assert not s.solve(assumptions=A)
    C = sorted(s.get_core() or [])
    for a in C[:]:
        B = [b for b in C if b!=a]
        if not s.solve(assumptions=B):
            C = B
    return tuple(a-77 for a in C)

for h,word in enumerate(sectors,1):
    E,D,I,N = disk(word)
    equal = h not in (1,5)
    counts = Counter()
    middles = {1,2,3}
    with Minisat22(bootstrap_with=color_cnf(N,(1,2) if equal else (1,2,3))) as s:
        print("ORIGINAL",h,"minimal constraint core",core(s,range(19)),flush=True)
    for t,U in enumerate(N):
        for keep in combinations(sorted(U),3):
            K = set(keep) & middles
            if len(K) < (2 if equal else 3):
                continue
            counts["targets"] += 1
            mandatory = {i for i in I[t] if (E[i-1][0]^E[i-1][1]^t) not in keep}
            possible = {v for v,J in enumerate(I)
                        if len(set(J)-mandatory)>=min(3,len(J))}
            F,p,arcs = deletion_cnf(E,D,I,t,keep)
            if len(possible)==19:
                counts["strict_local"] += 1
                with Minisat22(bootstrap_with=F) as ds:
                    if rooted(ds,arcs,[p(v) for v in possible]) is not None:
                        counts["strict_tree"] += 1
            # Also try the stronger necessary condition that the entire retained
            # triple is distinct, even if only two of its vertices are middles.
            assertions = [("middle",tuple(sorted(K)))]
            if set(keep)!=K:
                assertions.append(("triple",keep))
            for mode,distinct in assertions:
                with Minisat22(bootstrap_with=color_cnf(N,distinct)) as cs:
                    if cs.solve(assumptions=[act(v) for v in sorted(possible)]):
                        continue
                    counts[mode+"_local_core"] += 1
                    with Minisat22(bootstrap_with=F) as ds:
                        while True:
                            M = rooted(ds,arcs)
                            if M is None:
                                break
                            cut = {i for i in range(1,49) if i in M}
                            protected = [v for v,J in enumerate(I) if
                                         len(set(J)-cut)>=min(3,len(J))]
                            if not cs.solve(assumptions=[act(v) for v in protected]):
                                counts[mode+"_tree_core"] += 1
                                print("TREE HIT",h,t,keep,mode,"edges",
                                      [E[i-1] for i in sorted(cut)],
                                      "core",core(cs,protected),flush=True)
                                break
                            model = set(cs.get_model())
                            col = [next(c for c in colors if x(v,c) in model) for v in range(19)]
                            bad = [v for v,U0 in enumerate(N) if
                                   len({col[u] for u in U0})<min(3,len(U0))]
                            assert not set(bad).intersection(protected)
                            # Any preservation certificate must exclude this
                            # coloring by protecting at least one failed vertex.
                            ds.add_clause([p(v) for v in bad])
    print("DISK",h,dict(counts),flush=True)
```
