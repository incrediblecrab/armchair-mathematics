```python
from itertools import combinations as C
from functools import lru_cache
from threading import Timer
from pysat.formula import IDPool
from pysat.solvers import Solver

V = tuple(range(16))
pairs = list(C(V, 2))
# Sizes of the odd parts after removing the barrier; the first two
# parts contain x and y, respectively. Even components may be absorbed.
profiles = [(3,5), (5,3), (1,1,5), (1,3,3), (3,1,3),
            (1,1,1,3), (1,3,1,1), (3,1,1,1), (1,1,1,1,1)]

def audit(H):
    full = 65535
    G = [full ^ (1 << v) ^ H[v] for v in V]
    P = [1] + [0]*full
    halves = []
    for m in range(1, full+1):
        n = m.bit_count()
        if n > 8 or n % 2:
            continue
        a = m & -m
        r = m ^ a
        q = G[a.bit_length()-1] & r
        while q:
            b = q & -q
            P[m] += P[r ^ b]
            q ^= b
        if n == 8:
            halves.append(m)
    mismatch = sum(bool(P[m]) != bool(P[full ^ m]) for m in halves)
    cert = {}
    edges = [(i,j) for i,j in pairs if G[i] >> j & 1]
    for i,j in edges:
        p = (1 << i) | (1 << j)
        for m in halves:
            if m & p == p and P[full ^ m] and P[m] == P[m ^ p] > 0:
                cert[i,j] = (m, P[m], P[m ^ p], P[full ^ m])
                break
    print("candidate H adjacency masks", H, "delta(G)", min(x.bit_count() for x in G),
          "halves", len(halves), "mismatches", mismatch,
          "forced", len(cert), "of", len(edges), flush=True)
    if not mismatch and len(cert) == len(edges):
        print("certificate (residual bitmask, P(S), P(S-xy), P(Sc))", cert, flush=True)

def branch(diameter):
    ids = IDPool()
    edge = {p: ids.id() for p in pairs}
    def h(i,j):
        return edge[min(i,j), max(i,j)]

    with Solver(name="g4") as s:
        add = s.add_clause

        # A true output certifies at least k true inputs. Only the forward
        # implication is needed; actual counts can always realize all outputs.
        @lru_cache(None)
        def ge(xs, k):
            assert 1 <= k <= len(xs)
            if len(xs) == 1:
                return xs[0]
            z = ids.id()
            if k == 1:
                add([-z, *xs])
            else:
                mid = len(xs)//2
                a,b = xs[:mid],xs[mid:]
                for i in range(1,k+1):
                    cl = [-z]
                    if i <= len(a):
                        cl.append(ge(a,i))
                    if k+1-i <= len(b):
                        cl.append(ge(b,k+1-i))
                    add(cl)
            return z

        for v in V:
            row = tuple(h(v,w) for w in V if w != v)
            for six in C(row,6):
                add([-z for z in six])
            if diameter == 2:
                add([ge(row,3)])

        if diameter == 3:
            # Missing edge (2,7); the nonendpoints 0,1 have neighborhood B.
            B = tuple(range(3,8))
            for a in range(3):
                for b in B:
                    add([(-1 if (a,b) == (2,7) else 1)*h(a,b)])
            for z in V:
                if z not in (2,7):
                    add([-h(2,z), -h(7,z)])

            # Turn 1's necessary helper cuts, now linked to actual H-edges.
            W = (2, *range(8,16))
            rows = {w:tuple(h(w,b) for b in B) for w in W}
            helper = {(w,p):ids.id() for w in W for p in W if w != p}
            for w in W:
                hs = tuple(helper[w,p] for p in W if p != w)
                add([ge(rows[w],2), ge(hs,2)])
                for p in W:
                    if w != p:
                        add([-helper[w,p], h(w,p)])
                        add([-helper[w,p], ge(rows[p],4)])
            for p in W:
                for a,b in C([helper[w,p] for w in W if w != p],2):
                    add([-a,-b])
            allowed = profiles
        else:
            # Turn 1 ruled out all 3+5 witnesses, not only distance-three
            # ones. All remaining profiles give at least two common neighbors.
            allowed = profiles[2:]
            for x,y in pairs:
                domain = [z for z in V if z not in (x,y)]
                if x == 0:
                    domain = [z for z in domain if z <= 5]
                common = []
                for z in domain:
                    u = ids.id()
                    common.append(u)
                    add([-u,h(x,z)])
                    add([-u,h(y,z)])
                add([h(x,y),ge(tuple(common),2)])

            # Label N(0) as an initial segment; 15 is a nonneighbor.
            # If (0,15) has just two common neighbors, the profile table
            # puts them in distinct singleton parts, hence they are adjacent.
            for j in range(1,4):
                add([h(0,j)])
            for j in range(6,16):
                add([-h(0,j)])
            add([-h(0,5),h(0,4)])
            add([h(1,15)])
            add([h(2,15)])
            add([h(3,15),h(1,2)])

        # Encode an actual residual Tutte obstruction for EVERY H-nonedge.
        # Mark selectable vertices in each of five disjoint groups. Forbid
        # all intergroup G-edges except xy. Lower bounds suffice: shrink
        # each group to the selected profile, then choose the t unused
        # barrier vertices to complete the eight-set. No condition requires
        # every eight-set to be matchable.
        for x,y in pairs:
            D = [v for v in V if v not in (x,y)]
            groups = [[ids.id() for _ in D] for _ in range(5)]
            for j,v in enumerate(D):
                for a,b in C([g[j] for g in groups],2):
                    add([-a,-b])
                for i,g in enumerate(groups):
                    if i != 0:
                        add([-g[j],h(x,v)])
                    if i != 1:
                        add([-g[j],h(y,v)])
            for j,k in C(range(len(D)),2):
                z = h(D[j],D[k])
                for i,g in enumerate(groups):
                    for l,f in enumerate(groups):
                        if i != l:
                            add([-g[j],-f[k],z])
            choices = []
            for sizes in allowed:
                u = ids.id()
                choices.append(u)
                for i,n in enumerate(sizes):
                    need = n - int(i < 2)
                    if need:
                        add([-u,ge(tuple(groups[i]),need)])
            add([h(x,y),*choices])

        print("diameter", diameter, "built", ids.top, "variables", flush=True)
        timer = Timer(105,s.interrupt)
        timer.daemon = True
        timer.start()
        try:
            ok = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        print("diameter", diameter,
              {True:"SAT", False:"UNSAT", None:"UNKNOWN"}[ok],
              "conflicts", s.accum_stats()["conflicts"], flush=True)
        if ok:
            m = set(s.get_model())
            audit([sum(1 << w for w in V if w != v and h(v,w) in m) for v in V])
        ge.cache_clear()

branch(3)
branch(2)
```
