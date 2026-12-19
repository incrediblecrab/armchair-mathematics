```python
from itertools import combinations, permutations, product
from functools import lru_cache
from hashlib import sha256
from time import monotonic
import networkx as nx
from pysat.solvers import Minisat22

start = monotonic()
seed = b"kgAQpW??K?`????H?Ao?U?G??A???G??C??H??A???G???Q???E???J????????@???OC???A?????????@G????U????Ao???@??????O?????@G?????_????@G?????O?????@??????AO_?????o?????@W"
parents = [
    ("K4", nx.complete_graph(4)),
    ("K33", nx.complete_bipartite_graph(3, 3)),
    ("P", nx.petersen_graph()),
    ("584", nx.from_graph6_bytes(seed)),
]
assert all(nx.is_connected(G) and all(d == 3 for _, d in G.degree()) for _, G in parents)
assert len(parents[-1][1]) == 44

class Fragment:
    def __init__(self, G, root):
        self.ports = sorted(G[root])
        H = G.copy()
        H.remove_node(root)
        E = sorted(tuple(sorted(e)) for e in H.edges())
        self.internal_count = len(E)
        for i, v in enumerate(self.ports):
            leaf = len(G) + i
            H.add_edge(v, leaf)
            E.append((v, leaf))
        self.H, self.E = H, E
        self.inc = [[j for j, e in enumerate(E[:self.internal_count]) if v in e]
                    for v in self.ports]
        assert all(len(js) == 2 for js in self.inc)
        F = []
        for j in range(len(E)):
            xs = [self.x(j, c) for c in range(6)]
            F.append(xs)
            F.extend([-a, -b] for a, b in combinations(xs, 2))
        for i, j in combinations(range(len(E)), 2):
            a, b = E[i], E[j]
            if set(a) & set(b):
                colors = range(6)
            elif any(H.has_edge(s, t) for s in a for t in b):
                colors = range(2, 6)
            else:
                continue
            F.extend([-self.x(i, c), -self.x(j, c)] for c in colors)
        for i in range(3):
            for k in range(4):
                z = self.flag(i, k)
                xs = [self.x(j, k + 2) for j in self.inc[i]]
                F.append([-z] + xs)
                F.extend([-x, z] for x in xs)
        self.s = Minisat22(bootstrap_with=F)

    @staticmethod
    def x(j, c):
        return 6*j + c + 1

    def flag(self, i, k):
        return 6*len(self.E) + 4*i + k + 1

    def assumptions(self, i, state, exact):
        p, mask = divmod(state, 16)
        a = [self.x(self.internal_count+i, p)]
        for k in range(4):
            if not (mask >> k) & 1:
                a.append(-self.flag(i, k))
            elif exact:
                a.append(self.flag(i, k))
        return a

    def checked_witness(self):
        positive = set(x for x in self.s.get_model() if x > 0)
        digits = [next(c for c in range(6) if self.x(j, c) in positive)
                  for j in range(len(self.E))]
        for c in range(6):
            edges = [e for j, e in enumerate(self.E) if digits[j] == c]
            ends = {v for e in edges for v in e}
            assert len(ends) == 2*len(edges)
            if c >= 2:
                assert self.H.subgraph(ends).number_of_edges() == len(edges)
        masks = [sum(1 << (digits[j]-2) for j in js if digits[j] >= 2)
                 for js in self.inc]
        return "".join(map(str, digits)), masks

# Search for a compressed cover of all assignments. A vertex may use any
# exact state inside its envelope; neighboring envelopes must be disjoint.
# Bits 1,2,4,8 denote strong colors 2,3,4,5, respectively.
template = nx.petersen_graph()
env = {}
for cycle in ([0,1,2,3,4], [5,7,9,6,8]):
    for i, v in enumerate(cycle):
        w = cycle[(i+1) % 5]
        env[v,w], env[w,v] = 3, 12
for v in range(5):
    env[v,v+5], env[v+5,v] = 5, 10
assert len(env) == 30
assert all(not (env[v,w] & env[w,v]) for v,w in template.edges())
print("Template: 15/15 complementary joins, pendant color 0", flush=True)

cover = {}
for name, G in parents:
    failures = []
    digest = sha256()
    for r in sorted(G):
        f = Fragment(G, r)
        for cross in range(3):
            a, b = (i for i in range(3) if i != cross)
            masks = [0]*3
            masks[a], masks[b], masks[cross] = 3, 12, 5
            assumptions = [lit for i,m in enumerate(masks)
                           for lit in f.assumptions(i, m, False)]
            if not f.s.solve(assumptions=assumptions):
                failures.append((r, cross))
                continue
            digits, actual = f.checked_witness()
            assert digits[-3:] == "000" and all((s & ~m) == 0 for s,m in zip(actual,masks))
            cover[name,r,cross] = digits
            digest.update((digits+"\n").encode())
        f.s.delete()
    print("COVER", name, "passed", 3*len(G)-len(failures), "/", 3*len(G),
          "failures", failures, "witness_sha256", digest.hexdigest(), flush=True)
    print("root 0 witnesses, crossing port in sorted order:",
          [cover.get((name,0,i)) for i in range(3)], flush=True)

# Check explicitly that every port permutation and both template crossing
# masks are obtained by relabeling the strong colors in a checked witness.
strong_perms = list(permutations(range(4)))
def move_mask(m, q):
    return sum(1 << q[k] for k in range(4) if (m >> k) & 1)

covered_at = []
for v in sorted(template):
    demanded = [env[v,w] for w in sorted(template[v])]
    supported = 0
    for name,G in parents:
        for r in G:
            for order in permutations(range(3)):
                target = [demanded[i] for i in order]
                cross = next(i for i,m in enumerate(target) if m in (5,10))
                if (name,r,cross) not in cover:
                    continue
                a,b = (i for i in range(3) if i != cross)
                src = [0]*3
                src[a],src[b],src[cross] = 3,12,5
                assert any(all(move_mask(m,q) == t for m,t in zip(src,target))
                           for q in strong_perms)
                supported += 1
    covered_at.append(supported)
from math import prod
print("Labeled ordered choices covered at each template vertex:", covered_at,
      "certified product", prod(covered_at), "out of", (6*sum(len(g) for _,g in parents))**10,
      flush=True)

# Enumerate unrestricted exact states, modulo only genuine symmetries.
# A port has at most two incident internal strong colors. If its pendant
# is ordinary, at least one internal edge must be strong.
X = tuple(16*p+m for p in range(6) for m in range(16)
          if m.bit_count() <= 2 and (p >= 2 or m != 0)
          and (p < 2 or not (m & (1 << (p-2)))))
assert len(X) == 48
relabels = []
for ordinary in permutations(range(2)):
    for q in strong_perms:
        palette = ordinary + tuple(i+2 for i in q)
        relabels.append({x:16*palette[x//16]+move_mask(x%16,q) for x in X})

@lru_cache(None)
def state_reps(port_group):
    seen = set()
    reps = []
    for s in product(X, repeat=3):
        if s in seen:
            continue
        orb = set()
        for d in relabels:
            t = tuple(d[x] for x in s)
            orb.update((t[i],t[j],t[k]) for i,j,k in port_group)
        reps.append((s,len(orb)))
        seen.update(orb)
    assert sum(w for _,w in reps) == 48**3
    return reps

for name,G in parents:
    autos = list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    roots = [r for r in sorted(G) if min(g[r] for g in autos) == r]
    print("ROOT ORBITS", name, roots, "automorphisms", len(autos), flush=True)
    for r in roots:
        if monotonic()-start > 265:
            print("Enumeration budget reached before", name, r, flush=True)
            raise SystemExit
        f = Fragment(G,r)
        pg = tuple(sorted({tuple(f.ports.index(g[p]) for p in f.ports)
                           for g in autos if g[r] == r}))
        reps = state_reps(pg)
        queries = [{x:f.assumptions(i,x,True) for x in X} for i in range(3)]
        counts = [0]*4
        sat_orbits = 0
        digest = sha256()
        for idx,(s,weight) in enumerate(reps):
            if idx % 50 == 0 and monotonic()-start > 275:
                print("Partial root", name,r,idx,"of",len(reps),
                      "representatives; partial counts",counts, flush=True)
                f.s.delete()
                raise SystemExit
            if f.s.solve(assumptions=queries[0][s[0]]+queries[1][s[1]]+queries[2][s[2]]):
                sat_orbits += 1
                counts[sum(x//16 >= 2 for x in s)] += weight
                digest.update(bytes(s))
        f.s.delete()
        print("EXACT", name, "deleted",r,"root multiplicity",len({g[r] for g in autos}),
              "state orbits",sat_orbits,"/",len(reps),"labeled states",sum(counts),
              "by #strong pendants",counts,"SAT-reps digest",digest.hexdigest()[:20],
              "elapsed",round(monotonic()-start,1), flush=True)
```
