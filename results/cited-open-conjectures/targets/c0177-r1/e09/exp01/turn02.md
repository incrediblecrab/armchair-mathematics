```python
from functools import cache
import networkx as nx

# Sharpen the |D| bound for the specified transposition family.
# It is a ring of one 20-vertex fragment U and n=k-2 copies of F=P-01.
edges = [(0,1),(1,2),(2,3),(3,4),(4,0),
         (5,7),(7,9),(6,9),(6,8),(8,5)] + [(v,v+5) for v in range(5)]
F = nx.Graph([e for e in edges if e != (0,1)])
U = nx.Graph()
for off in (0,10):
    U.add_edges_from((off+u,off+v) for u,v in F.edges() if {u,v} != {6,9})
U.add_edges_from([(6,19),(16,9),(1,10)])
rad = (1,1,2,3)

def profiles(G, left, right, dlimit):
    N = len(G)
    full = (1<<N)-1
    ds = dict(nx.all_pairs_shortest_path_length(G))
    # A conflict path of length <=3 cannot use two different ring joins.
    assert ds[left][right] >= 2
    balls = [[sum(1<<w for w in range(N) if ds[v][w]<=r)
              for v in range(N)] for r in range(4)]
    adj = [balls[1][v] ^ (1<<v) for v in range(N)]

    def packs(avail, radius, limit):
        yield 0
        if limit:
            while avail:
                bit = avail & -avail
                avail ^= bit
                for rest in packs(avail & ~balls[radius][bit.bit_length()-1],
                                  radius, limit-1):
                    yield bit | rest

    @cache
    def biparts(rem):
        parts = []
        while rem:
            fr = rem & -rem
            side = [0,0]
            p = 0
            while fr:
                side[p] |= fr
                rem ^= fr
                nb = 0
                while fr:
                    v = fr & -fr
                    fr ^= v
                    nb |= adj[v.bit_length()-1]
                if nb & side[p]:
                    return None
                fr = nb & rem
                p ^= 1
            parts.append(tuple(side))
        return parts

    def profile(port, masks):
        return tuple(next((j for j in range(r) if balls[j][port]&m),r)
                     for r,m in zip(rad,masks))

    out = {}
    counts = [0]*(dlimit+1)
    for D in packs(full,3,dlimit):
        d = D.bit_count()
        for C in packs(full^D,2,N):
            low = full^C^D
            parts = biparts(low)
            if parts is None:
                continue
            As = [0]
            for a,b in parts:
                As = [s|t for s in As for t in (a,b)]
            counts[d] += len(As)
            for A in As:
                masks = (A, low^A, C, D)
                key = (profile(left,masks),profile(right,masks))
                if key not in out or d < out[key][0]:
                    w = ''.join(next(c for c,m in zip("ABCD",masks) if m>>v&1)
                                for v in range(N))
                    out[key] = (d,w)
    print("order, oriented colourings by |D|, distinct port-profile pairs:",
          N, counts, len(out))
    return out

# n fixed sheets each need >=1 D, and the proved witness costs n+2.
# Thus no optimum can use >2 D in U or >3 D in one F.
f = profiles(F,0,1,3)
u = profiles(U,0,11,2)
assert min(d for d,w in f.values()) == 1

def joins(a,b):
    return all(x+y >= r for x,y,r in zip(a,b,rad))

# First look for a short certificate that attains the fragment lower bound
# for all n by repeating a single, self-compatible F colouring.
lb = min(d for d,w in u.values())
single = next(((uw,fw) for (a,b),(d,uw) in u.items() if d == lb
               for (l,r),(e,fw) in f.items() if e == 1
               and joins(b,l) and joins(r,l) and joins(r,a)), None)
print("U lower bound, self-repeatable optimal U/F words:",lb,single)

# Exact minimum-cost transfer for all n. A state retains the original
# left port, the current right port, and minimum excess |D|-n (capped at 2).
steps = {}
for b in {b for a,b in list(u)+list(f)}:
    best = {}
    for (l,r),(d,w) in f.items():
        if joins(b,l):
            best[r] = min(best.get(r,(4,"")), (d-1,w))
    steps[b] = best

state = {ab:d for ab,(d,_) in u.items()}
paths = {ab:(w,) for ab,(_,w) in u.items()}
seen = {}
n = 0
while (key := tuple(sorted(state.items()))) not in seen:
    seen[key] = n
    if n:
        cost,ab = min((d,ab) for ab,d in state.items() if joins(*ab))
        print("k, exact minimum |D|, excess over k-2:",n+2,n+cost,cost)
        if n <= 4:
            words = paths[ab]
            graph = nx.disjoint_union_all([nx.convert_node_labels_to_integers(
                H,ordering="sorted") for H in [U]+[F]*n])
            graph.add_edge(11,20)
            for j in range(n-1):
                graph.add_edge(21+10*j,30+10*j)
            graph.add_edge(21+10*(n-1),0)
            w = "".join(words)
            assert all(i == j or w[i] != w[j] or d > rad["ABCD".index(w[i])]
                       for i,ds in nx.all_pairs_shortest_path_length(graph,cutoff=3)
                       for j,d in ds.items())
            print("  optimal U followed by F blocks:",words)
    nxt, np = {}, {}
    for (a,b),d in state.items():
        for r,(e,w) in steps[b].items():
            if d+e <= 2 and d+e < nxt.get((a,r),3):
                nxt[a,r] = d+e
                if n < 4:
                    np[a,r] = paths[a,b]+(w,)
    state, paths = nxt, np
    n += 1
print("Exact transfer state repeats: n =",n,"equals n =",seen[key],
      "where n=k-2.")
```
