```python
from collections import defaultdict, Counter
from operator import itemgetter
import random
import networkx as nx

def edge(u, v):
    return (u, v) if u < v else (v, u)

def edges(f):
    return [edge(v, f[(i+1) % len(f)]) for i, v in enumerate(f)]

def low(x):
    return x & -x

def build(mode, seed):
    rng = random.Random(seed)
    F = [list(range(7)), list(reversed(range(7)))]
    G = nx.cycle_graph(7)
    pent = [3, 12, 17, 6, 24]  # consecutive masks disjoint, including last/first
    col = pent + pent[:2]
    quads, history = [], []
    for step in range(7):
        z = len(G)
        avail = sorted(v for v in G if G.degree(v) == 2)
        if mode == "nested" and step:
            avail = list(range(z-4, z))
        y = rng.choice(avail)
        fi = rng.choice([i for i, f in enumerate(F) if y in f])
        f = F[fi]
        j = f.index(y)
        u, v = f[j-1], f[(j+1) % 7]
        p = list(range(z+1, z+5))
        G.add_edges_from([(u,z),(v,z)])
        nx.add_path(G, [y]+p+[z])
        F[fi] = [z if x == y else x for x in f]
        F.extend([[u,y]+p+[z], [y,v,z]+p[::-1]])
        quads.append(edges([u,y,v,z]))
        history.append((y,fi))
        bits = sorted(range(5), key=lambda h: not bool(col[y] & (1 << h)))
        rotate = lambda m: sum(1 << bits[h] for h in range(5) if m >> h & 1)
        col.extend([col[y]] + [rotate(m) for m in pent[1:]])
    assert len(G) == 42 and len(F) == 16 and nx.check_planarity(G)[0]
    assert all(c.bit_count() == 2 for c in col)
    assert all(not col[u] & col[v] for u,v in G.edges())
    return G, F, quads, col, history

def experiment(mode, seed, groups):
    G, F, quads, col, history = build(mode, seed)
    E = sorted(edge(u,v) for u,v in G.edges())
    idx = {e:i for i,e in enumerate(E)}
    inc = defaultdict(list)
    for j,f in enumerate(F):
        assert len(f) == len(set(f)) == 7
        for e in edges(f):
            inc[e].append(j)
    assert all(len(inc[e]) == 2 and inc[e][0] != inc[e][1] for e in E)
    Q = [sum(1 << idx[e] for e in q) for q in quads]

    # Every placement within one maximal degree-two chain has the same stretch.
    C, seen, chains, adj = nx.Graph(), set(), [], [[] for _ in F]
    for u in sorted(G):
        if G.degree(u) == 2:
            continue
        for v in sorted(G[u]):
            if edge(u,v) in seen:
                continue
            path = [u,v]
            while G.degree(path[-1]) == 2:
                path.append(next(w for w in G[path[-1]] if w != path[-2]))
            es = [edge(a,b) for a,b in zip(path,path[1:])]
            seen.update(es)
            f,g = inc[es[0]]
            assert all(set(inc[e]) == {f,g} for e in es)
            pair = edge(u,path[-1])
            assert pair[0] != pair[1] and not C.has_edge(*pair)
            C.add_edge(*pair, parity=len(es)%2)
            i = len(chains)
            chains.append((pair,len(es),idx[es[0]]))
            adj[f].append((g,i))
            adj[g].append((f,i))
    assert seen == set(E)
    matches = []
    def visit(rem, chosen, mark, mult):
        if not rem:
            crossed = sum((q & mark).bit_count() == 2 for q in Q)
            matches.append((crossed, chosen, mark, mult))
            return
        f = low(rem).bit_length()-1
        for g,i in adj[f]:
            if rem >> g & 1:
                _,length,j = chains[i]
                visit(rem ^ (1<<f) ^ (1<<g), chosen | 1<<i, mark | 1<<j, mult*length)
    visit((1<<16)-1, 0, 0, 1)
    matches.sort(reverse=True)

    # Exact unembedded graph isomorphism: suppress chains, compare length vectors
    # modulo ALL parity-preserving core automorphisms, also across the input bases.
    em = nx.algorithms.isomorphism.categorical_edge_match("parity", -1)
    GM = nx.algorithms.isomorphism.GraphMatcher
    for R,order,perms,covered in groups:
        mapping = next(GM(C,R,edge_match=em).isomorphisms_iter(), None)
        if mapping is not None:
            break
    else:
        R = C
        order = sorted(edge(a,b) for a,b in R.edges())
        oi = {e:i for i,e in enumerate(order)}
        perms = [itemgetter(*(oi[edge(m[a],m[b])] for a,b in order))
                 for m in GM(R,R,edge_match=em).isomorphisms_iter()]
        covered = set()
        groups.append((R,order,perms,covered))
        mapping = {v:v for v in C}
    oi = {e:i for i,e in enumerate(order)}
    positions = [oi[edge(mapping[a],mapping[b])] for (a,b),_,_ in chains]

    # A matched edge must join equal shores; every other edge must cross.
    tree = [0]*42
    for u,v in nx.bfs_edges(G,0):
        tree[v] = tree[u] | (1 << idx[edge(u,v)])
    accepted = crossing_reps = 0
    size_hist = Counter()
    example = None
    for crossed, chosen, mark, mult in matches:
        prof = [0]*len(order)
        for i,(_,length,_) in enumerate(chains):
            prof[positions[i]] = length + 2*((chosen >> i)&1)
        prof = tuple(prof)
        if prof in covered:
            continue
        covered.update(p(prof) for p in perms)
        side = [(t.bit_count() - (t & mark).bit_count()) % 2 for t in tree]
        colors = [c | (1 << (5+s)) for c,s in zip(col,side)]
        stretched = []
        for j,(u,v) in enumerate(E):
            a,b = colors[u],colors[v]
            if mark >> j & 1:
                assert (a & b).bit_count() == 1
                # Length three: the two internal triples are disjoint, each
                # taking two colors from the opposite end and one unused color.
                free = 127 & ~(a|b)
                x = (b & ~a) | low(free)
                y = (a & ~b) | (free ^ low(free))
                h = len(colors)
                colors.extend([x,y])
                stretched.extend([(u,h),(h,h+1),(h+1,v)])
            else:
                stretched.append((u,v))
        assert len(colors) == 58 and all(c.bit_count() == 3 for c in colors)
        assert all(not colors[u] & colors[v] for u,v in stretched)
        sizes = tuple(sorted(sum((c>>h)&1 for c in colors) for h in range(7)))
        assert sum(25-s for s in sizes) == 1 and max(sizes) == 25
        size_hist[sizes] += 1
        accepted += 1
        crossing_reps += bool(crossed)
        if example is None:
            example = (crossed, [e for j,e in enumerate(E) if mark>>j & 1], sizes)
    print(mode, seed, "history(y,face)", history,
          "\nraw_matchings", sum(m[3] for m in matches),
          "raw_crossing_twice", sum(m[3] for m in matches if m[0]),
          "compressed_matchings", len(matches), "new_isotypes", accepted,
          "new_crossing_reps", crossing_reps, "exact_laws", dict(size_hist),
          "\nfirst(crossed_quads,matched_edges,class_sizes)", example, flush=True)

groups = []
for mode,seed in [("nested",19),("branched",23),("branched",71)]:
    experiment(mode, seed, groups)
```
