```python
from itertools import permutations, product, combinations
from collections import Counter
import networkx as nx

# Explicit two-spine realization. Each spine is a bidirected 6L-cycle.
# Position 2j,2j+1 in a block denotes a_j,c_j on spine 0 and d_j,b_j
# on spine 1. Three heavy matchings are ab, ad, cd. Each odd vertex on
# spine 0 has one extra intra-spine outgoing arc to a distinct row;
# on spine 1 use the reverse of such a matching. The three unused rows
# per spine are joined by a matching directed from spine 1 to spine 0.
# Each individual matching arc may have its own block offset -1,0,+1.

def side_choices(L):
    N = 6*L
    shifts = sorted({d % L for d in (-1,0,1)})
    counts, examples = Counter(), {}
    for heads in permutations(range(6),3):
        targets = set(heads)
        for ds in product(shifts,repeat=3):
            origins = {t: 2*j+1-6*d for j,(t,d) in enumerate(zip(heads,ds))}
            if any((t-x) % N in (0,1,N-1) for t,x in origins.items()):
                continue  # loop or duplicate of a spine arc
            # A cut on this spine must use two deletions; the other spine
            # stays connected. At least one of the <=2 surviving intervals
            # is reached directly from it. An unreachable interval can
            # contain only internal-matching targets, hence has length <=3.
            witness = None
            for start in range(6):
                I = set()
                for h in range(3):
                    y = start+h
                    if y%6 not in targets:
                        break
                    I.add(y%N)
                    S = {(start-1)%N,(y+1)%N}
                    if all((x-x%6+origins[x%6])%N in I|S for x in I):
                        witness = (tuple(sorted(S)),tuple(sorted(I)))
                        break
                if witness:
                    break
            ok = witness is None
            counts[ok] += 1
            examples.setdefault(ok,(heads,ds,witness))
    return counts,examples

def graph(L,P,Q):
    N = 6*L
    G = nx.DiGraph()
    for b,x in product((0,1),range(N)):
        for s in (-1,1):
            G.add_edge(b*N+x,b*N+(x+s)%N)
    for b,(heads,ds,_) in enumerate((P,Q)):
        for i,j in product(range(L),range(3)):
            x = b*N+6*i+2*j+1
            y = b*N+(6*(i+ds[j])+heads[j])%N
            G.add_edge(*((x,y) if not b else (y,x)))
    rem = [sorted(set(range(6))-set(p[0])) for p in (P,Q)]
    heavy = []
    for i,j in product(range(L),range(3)):
        for t,u in [(0,1),(0,0),(1,0)]:
            x,y = 6*i+2*j+t, N+6*i+2*j+u
            G.add_edge(x,y)
            if i == 0:
                heavy.append((x,y))
        G.add_edge(N+6*i+rem[1][j],6*i+rem[0][j])
    assert G.number_of_edges() == 42*L
    assert Counter((G.in_degree(x),G.out_degree(x)) for x in G) == {
        (3,4):6*L,(4,3):6*L}
    return G,heavy

def direct(L,P,Q):
    N = 6*L
    G,H = graph(L,P,Q)
    out = [tuple(G[x]) for x in range(2*N)]
    inc = [tuple(G.pred[x]) for x in range(2*N)]
    def reached(adj,root,S,ban=None):
        seen,stack = {root},[root]
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y not in seen and y not in S and (x,y) != ban:
                    seen.add(y)
                    stack.append(y)
        return seen
    # Every nonempty S has a translate meeting block zero.
    anchor = set(range(6))|set(range(N,N+6))
    ss = [()] + [(x,) for x in sorted(anchor)] + sorted({
        tuple(sorted((x,y))) for x in anchor for y in range(2*N) if x != y})
    bad = 0
    for S in ss:
        root = next(x for x in range(2*N) if x not in S)
        bad += any(len(reached(adj,root,S)) != 2*N-len(S) for adj in (out,inc))
    paths = {}
    for e in H:
        x,y = e
        G.remove_edge(x,y)
        pp = list(nx.node_disjoint_paths(G,x,y,cutoff=3))
        assert len(pp) == 3
        assert all(p[0] == x and p[-1] == y and nx.is_path(G,p) for p in pp)
        interiors = [v for p in pp for v in p[1:-1]]
        assert len(interiors) == len(set(interiors))
        paths[e] = pp
        G.add_edge(x,y)
        if L <= 3:
            assert all(y in reached(out,x,S,e) for k in range(3)
                       for S in combinations(set(G)-{x,y},k))
    print(" direct L",L,"side parameters",P,Q,"intact bad / tested",bad,len(ss),
          "heavy types with separators 0/9; bypass paths for marked ad",
          paths[H[1]],flush=True)
    return bad == 0

for L in (1,2,3,4,5,8,16,33):
    cnt,ex = side_choices(L)
    d = len({v%L for v in (-1,0,1)})
    free = (6*d**3)**4  # 3 heavy matchings and one return matching
    print("L",L,"single spine admissible / good",sum(cnt.values()),cnt[True],
          "labelled graphs / intact",sum(cnt.values())**2*free,cnt[True]**2*free,
          flush=True)
    if L in (1,2,3,33):
        for flag,p in sorted(ex.items()):
            assert direct(L,p,ex[True]) == flag
```
