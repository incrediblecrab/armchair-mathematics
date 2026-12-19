```python
from itertools import combinations, combinations_with_replacement, product
from time import monotonic
from pysat.solvers import Solver

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

H = tuple((1 << ((i-1) % 6)) | (1 << ((i+1) % 6)) for i in range(6))
P = tuple(combinations_with_replacement(range(6), 3))
ix = {C:i for i,C in enumerate(P)}
M = [tuple(sorted({ix[tuple(sorted(t))] for t in product(
    *(tuple(bits(H[v] | (1 << v))) for v in C))})) for C in P]
root = ix[(1,2,3)]
opening = [ix[C] for C in ((0,2,4), (0,1,2), (2,3,4))]

def layers(g):
    N = tuple(a | (1 << v) for v,a in enumerate(g))
    full = (1 << len(g)) - 1
    W = [[full & ~(N[a] | N[b] | N[c]) for a,b,c in P]]
    near = []
    while True:
        cache = {0:0}
        for s in set(W[-1]) - {0}:
            b = 0
            for v in bits(s):
                b |= N[v]
            cache[s] = b
        z = [cache[s] for s in W[-1]]
        near.append(z)
        new = []
        for i,s in enumerate(W[-1]):
            for d in M[i]:
                s &= z[d]
                if not s:
                    break
            new.append(s)
        if new == W[-1]:
            return W, near
        W.append(new)

def ranks(g):
    W,Z = layers(g)
    return [next((h for h,L in enumerate(W,1) if not L[root] & 32), None)] + [
        next((h for h,L in enumerate(Z,2) if not L[d] & 32),None) for d in opening]

def paths(g, cap):
    out = []
    def walk(p,free):
        if len(p)==6:
            if p[0]<p[-1]:
                out.append(p)
            return
        v = p[-1]
        for u in bits(free & g[v]):
            walk(p+(u,),free & ~(g[v] | (1 << v)))
            if len(out)==cap:
                return
    for v in range(len(g)):
        walk((v,),((1 << len(g))-1) ^ (1 << v))
        if len(out)==cap:
            break
    return out

def remove(g,v):
    lo = (1 << v)-1
    return tuple((a & lo) | ((a >> (v+1)) << v) for i,a in enumerate(g) if i!=v)

def unrestricted(g,k):
    n = len(g)
    N = tuple(a | (1 << i) for i,a in enumerate(g))
    ps = tuple(combinations_with_replacement(range(n),k))
    idx = {C:i for i,C in enumerate(ps)}
    dest = []
    W = []
    for C in ps:
        d = 0
        for v in C:
            d |= N[v]
        W.append(((1<<n)-1) & ~d)
        dest.append(tuple({idx[tuple(sorted(t))] for t in
                           product(*(tuple(bits(N[v])) for v in C))}))
    turn = 1
    rr = None
    while True:
        if k==3 and rr is None and not W[idx[(1,2,3)]] & 32:
            rr = turn
        memo = {0:0}
        for s in set(W) - {0}:
            b = 0
            for r in bits(s):
                b |= N[r]
            memo[s] = b
        near = [memo[s] for s in W]
        new = []
        for i,s in enumerate(W):
            for d in dest[i]:
                s &= near[d]
                if not s:
                    break
            new.append(s)
        if new==W:
            return len(ps),sum(s.bit_count() for s in W),min(s.bit_count() for s in W),rr
        W = new
        turn += 1

# No upper bound on the order of the input graph is assumed. Each role
# added below is a robber reply to a particular cop-move history. Distinct
# labels do not force distinct vertices in the original strategy: replace
# a reused vertex by a fresh TRUE twin (P6 has no adjacent twin pair).
# Thus UNSAT rules out that entire finite strategy tree at every order.
# Conversely, a model is accepted only after checking the actual graph game.
def experiment(gate, seconds):
    end = monotonic() + seconds
    solver = Solver(name="cadical195")
    add = solver.add_clause
    n = 0
    E = {}
    def vertex():
        nonlocal n
        v = n
        for u in range(v):
            E[u,v] = len(E)+1
        n += 1
        return v
    def edge(a,b):
        return E[min(a,b),max(a,b)]
    for _ in range(8):
        vertex()
    for a,b in combinations(range(6),2):
        add([edge(a,b) if (H[a]>>b)&1 else -edge(a,b)])
    for a in range(6):
        add([edge(a,6) if (gate>>a)&1 else -edge(a,6)])
        add([-edge(a,7)])
    add([edge(6,7)])
    children = {}
    role = {5:(root,5)}
    last = None
    horizon = 2
    cuts = models = 0
    status = "time cutoff"
    while monotonic()<end:
        solver.conf_budget(1800)
        sat = solver.solve_limited()
        if sat is None:
            continue
        if not sat:
            status = "UNSAT strategy tree: confined capture by turn "+str(horizon)
            break
        yes = {v for v in solver.get_model() if v>0}
        g = [0]*n
        for (u,v),x in E.items():
            if x in yes:
                g[u] |= 1<<v
                g[v] |= 1<<u
        g = tuple(g)
        models += 1
        bad = paths(g,100)
        if bad:
            for p in bad:
                add([-edge(p[a],p[b]) if b==a+1 else edge(p[a],p[b])
                     for a,b in combinations(range(6),2)])
            cuts += len(bad)
            continue
        W,Z = layers(g)
        def survives(i,r,h):
            return bool(W[min(h-1,len(W)-1)][i] & (1<<r))
        if survives(root,5,horizon):
            last = (g,horizon)
            if W[-1][root] & 32:
                status = "explicit indefinite confined evasion"
                break
            horizon = next(h for h in range(horizon+1,len(W)+1) if not survives(root,5,h))
            print("gate",gate,"finite witness order",n,"root/pincer/L/R",ranks(g),
                  "next required survival horizon",horizon,flush=True)
        # Find a missing mandatory reply, descending through already-named
        # replies. Each added obligation is necessary even if all other
        # branches of the tree belong to a different play of the game.
        u,h = 5,horizon
        while True:
            i,r = role[u]
            assert h>=2 and not survives(i,r,h)
            z = Z[min(h-2,len(Z)-1)]
            fail = [d for d in M[i] if not z[d] & (1<<r)]
            assert fail
            def score(d):
                # Prefer short winning tactics; next prefer to extend a
                # narrow branch rather than duplicating a broad subtree.
                t = next(j for j,L in enumerate(Z) if not L[d] & (1<<r))
                return t, (u,d) not in children, (W[0][d] & (g[r]|(1<<r))).bit_count(),d
            d = min(fail,key=score)
            if (u,d) in children:
                u = children[u,d]
                h -= 1
                continue
            v = vertex()
            add([edge(v,r)])
            for a in set(P[d]):
                add([-edge(v,a)])
            children[u,d] = v
            role[v] = (d,v)
            break
        if n>85:
            status = "role budget, not UNSAT"
            break
    solver.delete()
    print("gate",gate,status,"target horizon",horizon,"roles",len(children),
          "SAT models",models,"induced-path cuts",cuts,flush=True)
    if last:
        g,h = last
        infinite = bool(layers(g)[0][-1][root] & 32)
        # Leave the witnesses for the nondominating cycle in place.
        for v in reversed(range(8,len(g))):
            a = remove(g,v)
            w,_ = layers(a)
            if (w[-1] if infinite else w[min(h-1,len(w)-1)])[root] & 32:
                g = a
        # Remove disconnected debris if deleting a role disconnected it.
        s = 1
        while True:
            t = s
            for i in bits(s):
                t |= g[i]
            if s==t:
                break
            s = t
        for v in reversed(range(len(g))):
            if not (s>>v)&1:
                g = remove(g,v)
        assert not paths(g,1)
        print("Reduced explicit graph, C6 then earlier-neighbor masks:",
              tuple(g[v] & ((1<<v)-1) for v in range(6,len(g))),
              "confined root/pincer/L/R",ranks(g),flush=True)
        if len(g)<=26:
            for k in (3,2,1):
                print(" unrestricted k / placements / surviving states / minimum per placement / root rank:",
                      k,*unrestricted(g,k),flush=True)

for m in (42,9):
    experiment(m,103)
```
