```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import cache
from time import monotonic

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def project(m,S):
    return sum(((m>>v)&1)<<i for i,v in enumerate(S))

def append(g,m):
    return tuple(a | (((m>>v)&1)<<len(g)) for v,a in enumerate(g))+(m,)

H = tuple((1<<((i-1)%6)) | (1<<((i+1)%6)) for i in range(6))
def graph(sig):
    g = H
    for m in sig:
        g = append(g,m)
    return g

def code(g,S):
    return sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(combinations(S,2)))

bad1,bad2 = {},{}
for p in permutations(range(6)):
    if p[0] < p[-1]:
        a = [0]*6
        for v,w in zip(p,p[1:]):
            a[v] |= 1<<w
            a[w] |= 1<<v
        bad1.setdefault(code(a,range(5)),set()).add(a[5])
        if a[4]&32:
            bad2.setdefault((code(a,range(4)),a[4]&15),set()).add(a[5]&15)

@cache
def classes(n,S):
    c = [0]*(1<<len(S))
    for m in range(1<<n):
        c[project(m,S)] |= 1<<m
    return c

@cache
def types(g):
    n = len(g)
    ok = (1<<(1<<n))-1
    for S in combinations(range(n),5):
        d = bad1.get(code(g,S))
        if d:
            c = classes(n,S)
            for x in d:
                ok &= ~c[x]
    return ok

@cache
def medges(g):
    n = len(g)
    ok = types(g)
    e = [ok if (ok>>m)&1 else 0 for m in range(1<<n)]
    for S in combinations(range(n),4):
        h,c = code(g,S),classes(n,S)
        for a in range(16):
            ban = sum(c[b] for b in bad2.get((h,a),()))
            if ban:
                for m in bits(c[a]&ok):
                    e[m] &= ~ban
    return tuple(e)

dihed = tuple(tuple((a+d*i)%6 for i in range(6)) for a in range(6) for d in (1,-1))
seed = ((),(5,),(11,),(21,),(5,85),(7,89),(11,42),(11,54))
def images(g,group):
    for p in group:
        for ext in permutations(range(6,len(g))):
            q = p+ext
            yield tuple(project(g[v],q[:i]) for i,v in enumerate(q) if i>=6),q
allboards = {s for t in seed for s,q in images(graph(t),dihed)}

@cache
def table(g):
    n = len(g)
    P = list(combinations_with_replacement(range(n),3))
    ix = {C:i for i,C in enumerate(P)}
    M = [tuple(sorted({ix[tuple(sorted(t))] for t in product(
        *(tuple(bits(g[v]|(1<<v))) for v in C))})) for C in P]
    return P,ix,M

def play(allow):
    # The graph itself has a FIXED labelling of the distinguished cycle.
    # A name transfer is allowed to relabel it ONLY by a symmetry of allow.
    sym = [p for p in dihed if {project(m,p) for m in allow}==allow]
    reps = sorted({min(s for s,q in images(graph(t),sym)) for t in allboards},
                  key=lambda sig:(len(sig),sig))
    lookup = {s:(j,q) for j,t in enumerate(reps) for s,q in images(graph(t),sym)}
    G = [graph(t) for t in reps]
    tr,adj,M,W = [],[],[],[]
    for j,g in enumerate(G):
        n = len(g)
        P,ix,mv = table(g)
        M.append(mv)
        ok = types(g)
        for m in tuple(bits(ok)):
            if not m&63 and any((g[v]&63) not in allow for v in bits(m)):
                ok ^= 1<<m
        zero = sum(1<<m for m in bits(ok) if not m&63)
        nongate = sum(1<<m for m in bits(ok) if m&63 and (m&63) not in allow)
        A = [a|(1<<i) for i,a in enumerate(g)]+[0]*(1<<n)
        for m in bits(ok):
            e = medges(g)[m]&ok
            if not m&63:
                e &= ~nongate
            elif (m&63) not in allow:
                e &= ~zero
            A[n+m] = m | ((e | (1<<m))<<n)
            for v in bits(m):
                A[v] |= 1<<(n+m)
        adj.append(A)
        univ = ((1<<n)-1)|(ok<<n)
        W.append([univ & ~(A[a]|A[b]|A[c]) for a,b,c in P])
        arcs = [[] for _ in P]
        for m in bits(ok):
            k = append(g,m)
            for S in [()]+[(v,) for v in range(6,n)]:
                order = tuple(range(6))+S+(n,)
                sig = tuple(project(k[v],order[:i]) for i,v in enumerate(order) if i>=6)
                if sig not in lookup:
                    continue
                jj,q = lookup[sig]
                mp = dict(zip(order,q))
                ix2 = table(G[jj])[1]
                for i,C in enumerate(P):
                    if all(v in mp for v in C) and (W[j][i]>>(n+m))&1:
                        arcs[i].append((1<<(n+m),jj,ix2[tuple(sorted(mp[v] for v in C))],1<<mp[n]))
        tr.append(arcs)
    ix = table(H)[1]
    profiles = []
    for mid in range(6):
        def place(*offset):
            return ix[tuple(sorted((mid+j)%6 for j in offset))]
        profiles.append((1<<((mid+3)%6),place(-1,0,1),
                         place(-2,0,2),place(-2,-1,0),place(0,1,2)))
    ranks = [[None]*4 for _ in profiles]
    turn = 1
    while True:
        T = []
        turn += 1
        for j,L in enumerate(W):
            near = []
            memo = {0:0}
            for s in L:
                if s not in memo:
                    b = 0
                    for t in bits(s):
                        b |= adj[j][t]
                    memo[s] = b
                near.append(memo[s])
            Tj = []
            for i,s in enumerate(L):
                for d in M[j][i]:
                    s &= near[d]
                    if not s:
                        break
                Tj.append(s)
            T.append(Tj)
            if j==0:
                for i,(b,_,*ds) in enumerate(profiles):
                    for z,d in enumerate(ds,1):
                        if ranks[i][z] is None and not near[d]&b:
                            ranks[i][z] = turn
        for j,ar in enumerate(tr):
            for i,arcs in enumerate(ar):
                s = T[j][i]
                for b,jj,ii,d in arcs:
                    if s&b and not T[jj][ii]&d:
                        s &= ~b
                T[j][i] = s
        for i,(b,u,*_) in enumerate(profiles):
            if ranks[i][0] is None and not T[0][u]&b:
                ranks[i][0] = turn
        if W==T:
            return len(G),turn,ranks
        W = T

gate = {m for m in bits(types(H)) if m and (types(append(H,m))>>64)&1}
hard = {9,18,36,21,42}
easy = gate-hard
# The dihedral action permutes the three opposite axes and independently
# swaps the two alternating triples. Thus cardinalities classify subsets
# of the five hard labels, but not their positions relative to the robber.
deadline = monotonic()+236
for include_easy,i,j in [(True,0,0),(True,1,0),(True,0,1),(False,1,0),(False,0,1),
                          (True,2,0),(True,1,1),(True,0,2),(False,2,0),(False,1,1),
                          (False,0,2),(True,3,0),(True,2,1),(True,1,2),(True,3,2)]:
    if monotonic()>deadline:
        break
    a = (easy if include_easy else set()) | set((9,18,36)[:i]) | set((21,42)[:j])
    nb,t,R = play(a)
    print("include easy / opposite axes / alternating parities:",include_easy,i,j,
          "core orbits / stabilization:",nb,t,
          "root ranks (cycle middle 0 through 5):",[q[0] for q in R],
          "middle 2 [root,pincer,left,right]:",R[2],flush=True)
```
