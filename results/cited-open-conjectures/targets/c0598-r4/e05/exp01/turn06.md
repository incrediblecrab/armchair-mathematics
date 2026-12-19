```python
from itertools import combinations, combinations_with_replacement, product
from time import monotonic
from pysat.solvers import Solver

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def paths6(g, limit):
    found = []
    def visit(path, free):
        if len(path) == 6:
            if path[0] < path[-1]:
                found.append(path)
            return
        v = path[-1]
        for w in bits(g[v] & free):
            visit(path+(w,), free & ~(g[v] | (1<<v)))
            if len(found) >= limit:
                return
    for v in range(len(g)):
        visit((v,), ((1<<len(g))-1) ^ (1<<v))
        if len(found) >= limit:
            break
    return found

def board(g, k=3, off=0):
    n = len(g)
    f = n if off else 6
    P = [C for C in combinations_with_replacement(range(f),k)
         if sum(v>=6 for v in C)<=off]
    ix = {C:i for i,C in enumerate(P)}
    N = [a|(1<<v) for v,a in enumerate(g)]
    W,M = [],[]
    for C in P:
        d = 0
        for v in C:
            d |= N[v]
        W.append(((1<<n)-1)&~d)
        opts = {tuple(sorted(t)) for t in product(
            *(tuple(bits(N[v]&((1<<f)-1))) for v in C))}
        M.append(tuple(ix[t] for t in opts if t in ix))
    if k==3:
        D = [ix[t] for t in ((1,2,3),(0,2,4),(0,1,2),(2,3,4))]
    else:
        D = []
    ranks = [None]*len(D)
    turn = 1
    while True:
        memo, near = {0:0}, []
        for s in W:
            if s not in memo:
                a = 0
                for r in bits(s):
                    a |= N[r]
                memo[s] = a
            near.append(memo[s])
        if D:
            if ranks[0] is None and not W[D[0]] & 32:
                ranks[0] = turn
            for j in range(1,4):
                if ranks[j] is None and not near[D[j]] & 32:
                    ranks[j] = turn+1
        new = []
        for i,s in enumerate(W):
            for d in M[i]:
                s &= near[d]
                if not s:
                    break
            new.append(s)
        if W==new:
            break
        W = new
        turn += 1
    first = [tuple(bits(W[i]&N[5])) for i in D[1:]]
    sizes = [s.bit_count() for s in W]
    return (len(P),sum(sizes),min(sizes),max(sizes)),ranks,first

H = tuple((1<<((v-1)%6)) | (1<<((v+1)%6)) for v in range(6))
def attach(g,m):
    return tuple(a|(((m>>i)&1)<<len(g)) for i,a in enumerate(g))+(m,)

# First check actual completions in which the hole is the bipartite crown
# of the pairs 0i,1j for i,j in {2,3,4}. The pair 01 has zero mask.
for q in (5,6,7,8):
    cycle = [(0,2),(1,3),(0,4),(1,2),(0,3),(1,4)]
    V = cycle + [p for p in combinations(range(q),2) if p not in cycle]
    g = tuple(sum(1<<j for j,y in enumerate(V) if set(x).isdisjoint(y)) for x in V)
    assert tuple(a&63 for a in g[:6])==H
    print("Crown in KG(%d,2), confined:"%q,board(g),flush=True)

# Search for a fixed finite graph realizing indefinite evasion against all
# cycle-confined moves. Vertices 6,7 are a zero and its adjacent gateway;
# the remaining vertices have arbitrary hole masks and arbitrary mutual edges.
def search(n, gate, seconds):
    end = monotonic()+seconds
    nxt = 0
    def var():
        nonlocal nxt
        nxt += 1
        return nxt
    E = {(a,b):var() for a,b in combinations(range(n),2)}
    def e(a,b):
        return E[min(a,b),max(a,b)]
    S = Solver(name="cadical195")
    add = S.add_clause
    for i,j in combinations(range(6),2):
        add([e(i,j) if H[i]&(1<<j) else -e(i,j)])
    for i in range(6):
        add([-e(i,6)])
        add([e(i,7) if gate&(1<<i) else -e(i,7)])
    add([e(6,7)])
    allowed = [m for m in range(64) if not paths6(attach(H,m),1)]
    for v in range(8,n):
        for m in set(range(64))-set(allowed):
            add([-e(i,v) if (m>>i)&1 else e(i,v) for i in range(6)])
    # Relabel free vertices by nondecreasing cycle mask, without restricting
    # their adjacency to either of the two pinned exterior vertices.
    for a in range(8,n-1):
        for j in range(6):
            for p in range(1<<(5-j)):
                clause = [-e(j,a),e(j,a+1)]
                for h in range(j+1,6):
                    for v in (a,a+1):
                        clause.append(-e(h,v) if (p>>(h-j-1))&1 else e(h,v))
                add(clause)

    P = list(combinations_with_replacement(range(6),3))
    ix = {C:i for i,C in enumerate(P)}
    W = [[var() for r in range(n)] for C in P]
    Q = [[var() for r in range(n)] for D in P]
    for i,C in enumerate(P):
        for r in range(n):
            for a in set(C):
                add([-W[i][r]] if a==r else [-W[i][r],-e(a,r)])
        dest = {ix[tuple(sorted(t))] for t in product(
            *(tuple(bits(H[a]|(1<<a))) for a in C))}
        for d in dest:
            for r in range(n):
                add([-W[i][r],Q[d][r]])
        for r in range(n):
            clause = [-Q[i][r], W[i][r]]  # the robber can pass
            for t in range(n):
                if t==r or t in C or (t<6 and any(H[a]&(1<<t) for a in C)):
                    continue
                if r<6 and t<6 and not H[r]&(1<<t):
                    continue
                z = var()
                add([-z,e(r,t)])
                add([-z,W[i][t]])
                clause.append(z)
            add(clause)
    add([W[ix[(1,2,3)]][5]])
    rounds = cuts = 0
    while monotonic()<end:
        S.conf_budget(2500)
        sat = S.solve_limited()
        if sat is None:
            continue
        if not sat:
            S.delete()
            return "UNSAT",rounds,cuts,None
        yes = {v for v in S.get_model() if v>0}
        g = [0]*n
        for (a,b),v in E.items():
            if v in yes:
                g[a] |= 1<<b
                g[b] |= 1<<a
        rounds += 1
        seen = 1
        while True:
            d = seen
            for i in bits(seen):
                d |= g[i]
            if d==seen:
                break
            seen = d
        if seen != (1<<n)-1:
            add([e(a,b) for a in bits(seen) for b in bits(((1<<n)-1)^seen)])
            continue
        ps = paths6(g,250)
        if not ps:
            S.delete()
            return "SAT",rounds,cuts,tuple(g)
        for p in ps:
            add([-e(p[a],p[b]) if b==a+1 else e(p[a],p[b])
                 for a,b in combinations(range(6),2)])
        cuts += len(ps)
    S.delete()
    return "UNKNOWN",rounds,cuts,None

start = monotonic()
found = set()
for n in (10,12,14,16,18):
    for gate in (9,42):
        if gate in found or monotonic()-start>215:
            continue
        status,models,cuts,g = search(n,gate,min(22,218-(monotonic()-start)))
        print("Rooted graph search n,gate,status,models,path cuts:",
              n,gate,status,models,cuts,flush=True)
        if g is None:
            continue
        found.add(gate)
        assert not paths6(g,1)
        print("Explicit graph: start C6 then append the earlier-neighbor masks",
              [g[i]&((1<<i)-1) for i in range(6,n)],flush=True)
        for k,off in ((3,0),(3,1),(3,3),(2,2),(1,1)):
            stat,ranks,first = board(g,k,off)
            print("  cops/off limit",k,off,"placements/states/min/max",stat,
                  "root/pincer/L/R ranks",ranks,"stable first replies",first,flush=True)
            if (k,off)==(3,0):
                assert ranks[0] is None
```
