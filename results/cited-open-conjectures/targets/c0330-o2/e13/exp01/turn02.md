```python
from collections import Counter
from itertools import combinations
from math import comb
import networkx as nx

# Check the missing input to the first run: Delta(F) <= 10.
# At the least failing s, F has no isolates (universal-vertex deletion).
# At a minimum-degree host vertex v, put D=N_G(v), X=N_F(v),
# |D|=s+t, L=|X|=13-t. Repairing vx gives a common s-clique:
# J=F[D] has a t-cover containing A_x=N_F(x) intersect D.
# Thus t>=0; for t=0 all of D would be isolated in F.
# Only t=1,2 remain to exclude. Write a=sum |A_x|, f=e(J).
# b=sum_X(d_G[X](x)-|A_x|)>=0, by minimum degree. E(F)>=79 gives:
def bcap(L, f, a):
    return 2*(L + comb(L, 2) + f - 79) + a

# t=1, J empty. Every D vertex is missed by some x; a colored x
# misses one D vertex. E(F)>=79 implies e(G[X])<=#colored-1.
# Distinct colors must be within distance 2 in G[X] (common s-clique),
# so all colored vertices form a single tree component, with no others
# in it. At distance 2 between distinct colors, the middle vertex
# must have one of those two colors to complete the common s-clique.
# Check representatives of any five distinct colors, all s>=4 at once.
trees = rep_sets = near_sets = valid_sets = 0
for n in range(5, 13):
    for tree in nx.nonisomorphic_trees(n):
        trees += 1
        paths = dict(nx.all_pairs_shortest_path(tree))
        for reps in combinations(range(n), 5):
            rep_sets += 1
            pairs = list(combinations(reps, 2))
            if any(len(paths[u][v]) > 3 for u,v in pairs):
                continue
            near_sets += 1
            possible = {u:{u} for u in reps}
            for u,v in pairs:
                path = paths[u][v]
                if len(path) == 3:
                    z = path[1]
                    possible[z] = possible.get(z, {u,v}) & {u,v}
            valid_sets += all(possible.values())
print("t=1 empty J: trees, five-rep sets, within distance 2, consistent:",
      trees, rep_sets, near_sets, valid_sets)
assert valid_sets == 0

# t=1, J nonempty: J is a star. For f=1 only its two endpoints
# can occur in A_x, leaving isolates in F. Otherwise its center p is
# the only cover, and no F-isolates forces the star to span D: f=s.
# Let q count x missing p; q+f<=Delta(F)=12. A repaired star edge
# needs an s-clique entirely in X adjacent in G to p. Each x missing p
# also needs s neighbors in X to repair xp (v cannot join that clique).
star_cases = []
for s in range(4, 13):
    for q in range(13-s):
        lower = s*(s-1) + q*(s-1)
        star_cases.append(lower - bcap(12, s, q))
print("t=1 spanning star: parameter pairs, minimum excess above budget:",
      len(star_cases), min(star_cases))
assert min(star_cases) > 0

# t=2, f=2 forces a=22, b=0, so G[X] is 2-regular on 11 vertices.
# Pairs farther apart than two (including disconnected pairs) must
# have the same A_x; distinct size-two profiles leave <s common D vertices.
def partitions(n, start=3):
    if n == 0:
        yield ()
    for k in range(start, n+1):
        for rest in partitions(n-k, k):
            yield (k,) + rest

cycle_results = {}
for lens in partitions(11):
    X = nx.disjoint_union_all([nx.cycle_graph(k) for k in lens])
    eq = nx.Graph()
    eq.add_nodes_from(X)
    for u in X:
        near = nx.single_source_shortest_path_length(X, u, cutoff=2)
        eq.add_edges_from((u,v) for v in X if v not in near)
    cycle_results[lens] = nx.number_connected_components(eq)
print("t=2, f=2: forced profile classes by cycle lengths:", cycle_results)
assert all(val == 1 for val in cycle_results.values())
# A common profile covering f>0 includes a nonisolated J vertex;
# that vertex sees all 11 of X in F and exceeds Delta(F)=11.

# Exhaust all t=2 neighborhood shapes, using a chosen cover {0,1}.
# Outside this pair, group vertices by neighborhood in it: 00,01,10,11.
# At most 22 isolated vertices outside the pair can be hit by the A_x.
# The other class sizes are bounded by Delta(F)=11. No upper s cutoff.
def all_covers(edges, N):
    if not edges:
        return set(combinations(range(N), 2))
    ans = set()
    for u in edges[0]:
        left = [e for e in edges if u not in e]
        others = set(range(N)) - {u} if not left else set.intersection(*map(set, left))
        ans.update(tuple(sorted((u,v))) for v in others)
    return ans

def alpha(mask, adj):
    # Maximum independent set in J[mask], using the chosen cover {0,1}.
    best = 0
    for sub in range(4):
        if sub & ~mask or (sub == 3 and adj[0] & 2):
            continue
        outside = mask & ~3
        for u in (0,1):
            if sub & (1 << u):
                outside &= ~adj[u]
        best = max(best, sub.bit_count() + outside.bit_count())
    return best

counts = Counter()
multi_margins = []
unique_margins = []
unknown = []
for pq in (0,1):
    for both in range(12-pq):
        for only0 in range(12-pq-both):
            for only1 in range(only0+1):  # swap cover vertices if needed
                for zero in range(23):
                    N = 2+zero+only0+only1+both
                    s = N-2
                    if s < 4:
                        continue
                    edges = [(0,1)] if pq else []
                    idx = 2+zero
                    for typ,num in ((1,only0),(2,only1),(3,both)):
                        for v in range(idx,idx+num):
                            edges.extend((u,v) for u in (0,1) if typ & (1 << u))
                        idx += num
                    f = len(edges)
                    counts["generated"] += 1
                    if bcap(11, f, 22) < 0:
                        counts["budget f<2"] += 1
                        continue
                    cov = all_covers(edges, N)
                    adj = [0]*N
                    for u,v in edges:
                        adj[u] |= 1 << v
                        adj[v] |= 1 << u
                    usable = set().union(*cov)
                    if any(not adj[y] and y not in usable for y in range(N)):
                        counts["forced isolate"] += 1
                        continue
                    if f == 2:
                        counts["2-regular certificate"] += 1
                        continue
                    if len(cov) == 1:
                        # U=D\{0,1} is a host s-clique, complete to X and v.
                        # On T=V\U, sum(d_G-s-2)<=w-4, w=#missing U--T edges.
                        d = max(only0+both, only1+both)
                        w = only0+only1+2*both
                        assert w >= s
                        if d >= 4:
                            # Repair py for a cover vertex p missing d of U
                            # and y among those d. A common s-clique needs
                            # >=d outside U. It cannot include v. If the
                            # other cover vertex participates, >=d-1 X
                            # vertices have empty A_x; otherwise >=d X
                            # vertices have |A_x|<=1.
                            lower = min((d-1)*(d-2), d*(d-2))
                            unique_margins.append(lower-(w-4))
                            assert lower > w-4
                            counts["unique: clique surplus"] += 1
                        else:
                            # Even marked, no T vertex can reach center degree
                            # s+6: its original surplus over s+2 is <=2.
                            # The center must be U. If p misses >=2 of U,
                            # repairing just one such edge cannot admit p.
                            assert w-4 <= 2 and d >= 2
                            counts["unique: forced center"] += 1
                        continue

                    forced = set.intersection(*map(set, cov))
                    # For a forced cover vertex p, a <= 11 + #x missing p
                    # <= 22 - d_J(p), since every A_x avoiding p has size <=1.
                    upper = bcap(11, f, 22-max((adj[p].bit_count() for p in forced), default=0))
                    lower = 0
                    full = (1 << N)-1
                    for u,v in edges:
                        common = full & ~(adj[u] | adj[v])
                        need = s-alpha(common, adj)
                        if need >= 2:
                            # v_min cannot coexist with an X vertex in the
                            # common clique, so >=need clique vertices are in
                            # X. They avoid both marked ends in their A_x;
                            # every cover meets the edge, hence |A_x|<=1.
                            lower = max(lower, need*(need-2))
                    multi_margins.append(lower-upper)
                    if lower <= upper:
                        unknown.append((pq,zero,only0,only1,both,lower,upper))
                    else:
                        counts["multiple: clique surplus"] += 1
print("t=2 parameter tuples (not isomorphism counts):", dict(counts))
print("minimum surplus contradiction margins (multiple covers, unique large d):",
      min(multi_margins), min(unique_margins))
print("unexcluded t=2 tuples:", len(unknown), unknown[:5])
assert not unknown
assert counts["generated"] == sum(counts.values())-counts["generated"]
```
