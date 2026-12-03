```python
from itertools import combinations, permutations, product
from collections import Counter

I, V = range(7), range(14)
FULL = (1 << 14) - 1

def mask(xs):
    return sum(1 << x for x in xs)

def members(m):
    return [v for v in V if m & (1 << v)]

def transpose(rows):
    return [mask(i for i, row in enumerate(rows) if row & (1 << j))
            for j in range(len(rows))]

def tau(m):
    return ((m & 127) << 7) | (m >> 7)

# Bit s denotes one particular vertex-deletion scenario, including S=empty.
cuts = [mask(c) for size in range(4) for c in combinations(V, size)]
assert len(cuts) == 470
live = [mask(s for s, S in enumerate(cuts) if not S & (1 << v)) for v in V]
by_size = [mask(s for s, S in enumerate(cuts) if S.bit_count() == j)
           for j in range(4)]
roots = [0] * 14
for s, S in enumerate(cuts):
    left = FULL ^ S
    roots[(left & -left).bit_length() - 1] |= 1 << s
seeds = [[live[u] if v == u else 0 for v in V] for u in V]

def five(m):
    xs = members(m)
    assert 4 <= len(xs) <= 5
    return tuple(xs + xs[-1:] * (5 - len(xs)))

def reach(pred, seed, goal=-1, need=0):
    r = seed.copy()
    while True:
        changed = False
        for v, (a, b, c, d, e) in enumerate(pred):
            z = r[v] | (live[v] & (r[a] | r[b] | r[c] | r[d] | r[e]))
            if z != r[v]:
                r[v] = z
                changed = True
        if not changed or (goal >= 0 and r[goal] & need == need):
            return r

base = [mask((i + t) % 7 for t in (-2, -1, 1, 2)) for i in I]
opts = {(i, d): [(sum(1 << (3*j) for j in c), base[i] ^ mask(c))
                 for c in combinations(members(base[i]), d)]
        for i in I for d in (1, 2)}
H = []
target = {}
for g in I:
    h = [mask(j for j in I if abs(i-j) == 1 or i == j == g) for i in I]
    H.append(h)
    # P initially receives four internal arcs per column. To finish at five,
    # remove h[j].bit_count()-1 internal arcs entering p_j.
    target[sum((row.bit_count()-1) << (3*j) for j, row in enumerate(h))] = g
assert len(target) == 7

def representatives(g):
    return [(7+i, i+1) for i in range(6)] + [(7+g, g)]

surv = [0]*7
strong = [0]*7
failed_deletions = [0]*4
hist = Counter()
rep_hits = Counter()
best = None
best_score = -1
trials = paths = 0

for a, b, c, d in permutations(I, 4):
    if a > d:
        continue
    paths += 1
    light = [0]*7
    for i, j in ((a,b), (b,c), (c,d)):
        light[i] |= 1 << j
        light[j] |= 1 << i
    for A, B, C, D in product(opts[a,1], opts[b,2], opts[c,2], opts[d,1]):
        trials += 1
        # Three bits per column suffice: no column loses more than four.
        g = target.get(A[0]+B[0]+C[0]+D[0])
        if g is None:
            continue
        surv[g] += 1
        t = base.copy()
        t[a], t[b], t[c], t[d] = A[1], B[1], C[1], D[1]
        tt = transpose(t)
        out = ([t[i] | (light[i] << 7) for i in I] +
               [H[g][i] | (tt[i] << 7) for i in I])
        inc = transpose(out)
        assert [x.bit_count() for x in out] == [4]*7 + [5]*7
        assert [x.bit_count() for x in inc] == [5]*7 + [4]*7
        assert all(not (out[v] >> v & 1) and inc[v] == tau(out[(v+7)%14])
                   for v in V)

        pred = list(map(five, inc))
        fwd = reach(pred, roots)
        rev = reach(list(map(five, out)), roots)
        bad = 0
        for v in V:
            bad |= live[v] & ~(fwd[v] & rev[v])
        if bad:
            for j in range(4):
                failed_deletions[j] += (bad & by_size[j]).bit_count()
            continue
        strong[g] += 1

        flags = []
        for j, (u, v) in enumerate(representatives(g)):
            assert inc[v] & (1 << u)
            saved = pred[v]
            pred[v] = five(inc[v] ^ (1 << u))
            need = live[u] & live[v]
            r = reach(pred, seeds[u], v, need)
            pred[v] = saved
            critical = bool(need & ~r[v])
            flags.append(critical)
            rep_hits[j] += int(critical)
        pairs, fixed = sum(flags[:6]), int(flags[6])
        hist[pairs, fixed] += 1
        score = 2*pairs + fixed
        if score > best_score:
            best_score = score
            best = (g, (a,b,c,d), out, flags)

assert paths == 420 and trials == 420*576
assert surv == surv[::-1] and strong == strong[::-1]
assert sum(hist.values()) == sum(strong)
print("labeled assignments before degree filter:", 7*trials)
print("degree-correct by diagonal:", surv, "total:", sum(surv))
print("strongly 4-connected by diagonal:", strong, "total:", sum(strong))
print("failing (degree-correct graph,S) counts by |S|:", failed_deletions)
print("histogram (critical path pairs, critical diagonal):", sorted(hist.items()))
print("critical counts by path representative, then diagonal:",
      [rep_hits[j] for j in range(7)])
print("minimal graphs:", hist[6,1], "maximum critical heavy arcs:", best_score)

if best is not None:
    g, path, out, flags = best
    print("best example: diagonal, light path, out-masks (p_i=i, q_i=7+i):",
          g, path, out)

    # Independent scalar verification and explicit certificates for this graph.
    def flood(rows, S, u):
        seen = todo = 1 << u
        while todo:
            bit = todo & -todo
            todo ^= bit
            new = rows[bit.bit_length()-1] & ~(seen | S)
            seen |= new
            todo |= new
        return seen

    inc = transpose(out)
    for S in cuts:
        left = FULL ^ S
        u = (left & -left).bit_length()-1
        assert flood(out, S, u) == flood(inc, S, u) == left
    print("scalar connectivity checks passed:", len(cuts))

    first_spare = None
    critical_edges = set()
    for flag, (u,v) in zip(flags, representatives(g)):
        rows = out.copy()
        rows[u] ^= 1 << v
        witness = None
        for S in cuts:
            if S & ((1 << u) | (1 << v)):
                continue
            X = flood(rows, S, u)
            if not X & (1 << v):
                witness = (X, S, FULL ^ (X | S))
                break
        assert bool(witness) == flag
        if not flag:
            if first_spare is None:
                first_spare = (u,v)
            continue
        X, S, Y = witness
        for i,j,x,s,y in ((u,v,X,S,Y), ((v+7)%14,(u+7)%14,tau(Y),tau(S),tau(X))):
            assert (x | s | y) == FULL and not ((x&s) | (s&y) | (x&y))
            assert s.bit_count() == 3
            assert [(l,r) for l in members(x) for r in members(out[l] & y)] == [(i,j)]
            critical_edges.add((i,j))
            print("critical arc, unique-crossing (X,S,Y) masks:", (i,j), (x,s,y))
    assert len(critical_edges) == best_score
    degree_critical = [(u,v) for u in V for v in members(out[u])
                       if out[u].bit_count() == 4 or inc[v].bit_count() == 4]
    assert len(degree_critical) == 50
    print("additional degree-critical arcs:", len(degree_critical))

    if first_spare is not None:
        import networkx as nx
        u, v = first_spare
        G = nx.DiGraph()
        G.add_edges_from((i,j) for i in V for j in members(out[i]) if (i,j)!=(u,v))
        bypasses = list(nx.node_disjoint_paths(G, u, v, cutoff=4))
        interior = [z for p in bypasses for z in p[1:-1]]
        assert len(bypasses) == 4 and len(set(interior)) == len(interior)
        assert all(p[0] == u and p[-1] == v and len(p) > 2
                   and all(out[i] & (1 << j) for i,j in zip(p,p[1:]))
                   for p in bypasses)
        print("dispensable arc and four internally disjoint bypasses:", (u,v), bypasses)
```
