```python
from itertools import combinations, combinations_with_replacement, islice
from collections import Counter, defaultdict
from time import monotonic
import base64, zlib
import numpy as np
import networkx as nx
from pysat.solvers import Minisat22

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def paths(A, k):
    full = (1 << len(A)) - 1
    def extend(p, avail):
        if len(p) == k:
            if p[0] < p[-1]:
                yield p
            return
        last = p[-1]
        for x in bits(avail & A[last]):
            yield from extend(p + (x,), avail & ~A[last] & ~(1 << x))
    for v in range(len(A)):
        yield from extend((v,), full ^ (1 << v))

def holes(A):
    for k in (4, 5, 6):
        for p in paths(A, k - 1):
            if min(p) != p[0]:
                continue
            used = sum(1 << v for v in p)
            possible = A[p[0]] & A[p[-1]] & ~used
            for v in p[1:-1]:
                possible &= ~A[v]
            for w in bits(possible):
                if w > p[1]:
                    yield used | (1 << w)

def fixed_point(A, k):
    n = len(A)
    D = [a | (1 << i) for i, a in enumerate(A)]
    nb = [list(bits(d)) for d in D]
    full = (1 << n) - 1
    E = np.full((n,) * k, full, dtype=np.uint32)
    for axis in range(k):
        shape = [1] * k
        shape[axis] = n
        E &= np.array([full ^ d for d in D], dtype=np.uint32).reshape(shape)
    ix = tuple(np.asarray(z) for z in zip(*combinations_with_replacement(range(n), k)))
    def count(T):
        return sum(int(m).bit_count() for m in T[ix])
    history = [count(E)]
    while True:
        reply = np.zeros_like(E)
        for r, d in enumerate(D):
            reply |= np.where((E & (1 << r)) != 0, np.uint32(d), np.uint32(0))
        for axis in range(k):
            src = np.moveaxis(reply, axis, 0)
            dst = np.empty_like(src)
            for v in range(n):
                dst[v] = np.bitwise_and.reduce(src[nb[v]], axis=0)
            reply = np.moveaxis(dst, 0, axis)
        nxt = E & reply
        if np.array_equal(nxt, E):
            return E[ix], tuple(history)
        E = nxt
        history.append(count(E))

def warm_start(n):
    # Three private holes; the third hub sees opposite vertices of its square.
    # This is a phase hint, not a restriction on the SAT search.
    A = [0] * n
    def join(u, v):
        A[u] |= 1 << v
        A[v] |= 1 << u
    X, Y, Z = [0,1,2,3,4,7], list(range(8,14)), list(range(14,18))
    for bag in (X, Y, Z):
        for i, v in enumerate(bag):
            join(v, bag[i-1])
    for u, bag in [(6,X), (5,Y), (18,[14,16])]:
        for v in bag:
            join(u,v)
    for u,v in combinations([5,6,18], 2):
        join(u,v)
    for v in range(19,n):
        for w in list(bits(A[18] | (1 << 18))):
            join(v,w)
    order = list(range(7)) + sorted(range(7,n),
             key=lambda v: tuple((A[v] >> i) & 1 for i in range(7)))
    return [sum(((A[v] >> w) & 1) << j for j,w in enumerate(order)) for v in order]

def search(n, seconds):
    t0 = monotonic()
    V = range(n)
    pairs = list(combinations(V,2))
    triples = list(combinations(V,3))
    full = (1 << n) - 1
    S = Minisat22()
    add = S.add_clause
    top = 0
    def var():
        nonlocal top
        top += 1
        return top
    e = [[0]*n for _ in V]
    for u,v in pairs:
        e[u][v] = e[v][u] = var()
    for i,j in combinations(range(5),2):
        add([e[i][j] if j == i+1 else -e[i][j]])
    for i in range(5):
        add([-e[5][i]])
    # Along a shortest route from the pinned path to an anticomplete
    # vertex there is one at distance two. Label it 5 and its connector 6.
    add([e[5][6]])
    add([e[6][i] for i in range(5)])
    for u in range(7,n-1):
        g = []
        for i in range(7):
            x,y = e[i][u],e[i][u+1]
            add(g + [-x,y])
            if i < 6:
                z = var()
                add(g + [-x,-y,z])
                add(g + [x,y,z])
                g = [-z]

    def witness(guards, cycle):
        lengths = (4,5,6) if cycle else (5,)
        pool = [v for v in V if v not in guards]
        L = max(lengths)
        pos = [{v:var() for v in pool} for _ in range(L)]
        switch = {k:var() for k in lengths}
        add(list(switch.values()))
        for i in range(L):
            for k in lengths:
                if i < k:
                    add([-switch[k]] + list(pos[i].values()))
            for v,x in pos[i].items():
                for g in guards:
                    add([-x,-e[v][g]])
                for j in range(i):
                    add([-x,-pos[j][v]])
        for i in range(L-1):
            for v in pool:
                a = var()
                for w,x in pos[i].items():
                    if v == w:
                        add([-x,-a])
                    else:
                        edge = e[w][v]
                        add([-x,-a,edge])
                        add([-x,a,-edge])
                for j in range(i+1,L):
                    for k in lengths:
                        if j < k:
                            adjacent = j == i+1 or (cycle and i == 0 and j == k-1)
                            add([-switch[k],-pos[j][v],a if adjacent else -a])
        # Each active position can be read by taking any one selected vertex;
        # cross-position clauses enforce distinctness and every required edge.

    seed = warm_start(n)
    phase = [e[u][v] if seed[u] & (1<<v) else -e[u][v] for u,v in pairs]
    S.set_phases(phase)
    count = Counter()
    seen = defaultdict(list)
    hist = Counter()
    first = True
    strongest = None
    status = "time budget"
    while monotonic()-t0 < seconds:
        S.conf_budget(600)
        sat = S.solve_limited(assumptions=phase if first else [])
        if sat is None:
            count["conflict_budget_returns"] += 1
            continue
        if not sat:
            if first:
                raise AssertionError("seed violates pin or symmetry convention")
            status = "UNSAT after blocking tested losses"
            break
        model = S.get_model()
        A = [0]*n
        assignment = []
        for u,v in pairs:
            lit = e[u][v]
            yes = model[lit-1] > 0
            assignment.append(lit if yes else -lit)
            if yes:
                A[u] |= 1<<v
                A[v] |= 1<<u
        is_seed = first
        first = False
        count["models"] += 1
        D = [a | (1<<i) for i,a in enumerate(A)]
        rejected = False

        remaining = full
        while remaining:
            component = remaining & -remaining
            frontier = component
            while frontier:
                expansion = 0
                for v in bits(frontier):
                    expansion |= A[v]
                frontier = expansion & ~component
                component |= frontier
            remaining &= ~component
            if component != full:
                add([e[u][v] for u in bits(component) for v in bits(full ^ component)])
                count["connectivity_cuts"] += 1
                rejected = True

        for u,v,w in triples:
            if D[u] | D[v] | D[w] == full:
                choices = []
                for x in V:
                    if x not in (u,v,w):
                        z = var()
                        choices.append(z)
                        for g in (u,v,w):
                            add([-z,-e[x][g]])
                add(choices)
                count["dominating_triple_cuts"] += 1
                rejected = True

        bad = list(islice(paths(A,6),256))
        for p in bad:
            add([-e[p[i]][p[j]] if j==i+1 else e[p[i]][p[j]]
                 for i,j in combinations(range(6),2)])
        count["P6_cuts"] += len(bad)
        if bad:
            if is_seed:
                raise AssertionError(("P6 in seed",bad[0]))
            continue

        P = [sum(1<<v for v in p) for p in paths(A,5)]
        H = list(holes(A))
        assert len(H) == len(set(H))
        def avoidance(objects):
            return [sum(1<<i for i,m in enumerate(objects) if not d&m) for d in D]
        singles = avoidance(P)
        hh = avoidance(H)
        deficient1 = [u for u in V if not singles[u]]
        deficient2 = [(u,v) for u,v in pairs if not (hh[u] & hh[v])]
        for u in deficient1[:3]:
            witness((u,),False)
            count["single_witness_encodings"] += 1
        deficient2.sort(key=lambda uv:(full ^ (D[uv[0]]|D[uv[1]])).bit_count())
        for uv in deficient2[:4]:
            witness(uv,True)
            count["pair_witness_encodings"] += 1
        if rejected or deficient1 or deficient2:
            if is_seed:
                raise AssertionError(("deficient seed",rejected,deficient1,deficient2))
            continue

        # Lazy isomorphism-class blocking: forbid this labeled projection
        # (all auxiliary assignments), and test the game once per exact class.
        add([-l for l in assignment])
        G = nx.Graph()
        G.add_nodes_from(V)
        G.add_edges_from((u,v) for u,v in pairs if A[u] & (1<<v))
        bucket = seen[tuple(sorted(d for _,d in G.degree()))]
        if any(nx.is_isomorphic(G,F) for F in bucket):
            count["isomorphic_survivors_skipped"] += 1
            continue
        bucket.append(G)
        count["surviving_classes"] += 1
        E, steps = fixed_point(A,3)
        hist[len(steps)-1] += 1
        if is_seed:
            E2, steps2 = fixed_point(A,2)
            print("SEED",n,"edges",G.number_of_edges(),"P5",len(P),"P6",len(bad),
                  "holes",dict(Counter(m.bit_count() for m in H)),
                  "min_P5_per_vertex",min(s.bit_count() for s in singles),
                  "min_holes_per_pair",min((hh[u]&hh[v]).bit_count() for u,v in pairs),
                  "2cop_rounds",steps2,"2cop_empty_openings",int((E2==0).sum()),
                  "3cop_rounds",steps,"3cop_empty_openings",int((E==0).sum()),flush=True)
        if np.all(E != 0):
            print("COUNTEREXAMPLE",n,"adjacency",[list(bits(a)) for a in A],
                  "induced_P6",len(bad),"rounds",steps,"openings",len(E),
                  "min_safe_starts",min(int(m).bit_count() for m in E),
                  "closed_set_uint32le_sorted_triples_zlib_b85",
                  base64.b85encode(zlib.compress(E.astype("<u4").tobytes())).decode(),flush=True)
            S.delete()
            return True
        score = (len(steps), steps[1] if len(steps)>1 else 0)
        if strongest is None or score > strongest[0]:
            strongest = (score,steps,A[:])
        if count["models"] % 30 == 0:
            S.set_phases(phase)
    S.delete()
    print("ORDER",n,status,dict(count),"three_cop_deletion_round_histogram",dict(hist),
          "longest_example_(score,round_sizes,adjacency_masks)",strongest,
          "seconds",round(monotonic()-t0,2),flush=True)
    return False

for n in (19,20,21):
    if search(n,55):
        break
```
