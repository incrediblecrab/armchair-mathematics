```python
from itertools import combinations as C
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher

# Build the exact side catalogue needed to extend the 12+12+1 test
# to 12+11+2 and 11+11+3. Generate maximal triangle-free red hosts,
# enumerate their AP6-free orders, then delete red edges in those orders.
def maximal_hosts(n):
    hosts = [nx.empty_graph(1)]
    for k in range(1, n):
        out = defaultdict(list)
        for G in hosts:
            adj = [sum(1 << j for j in G[i]) for i in range(k)]
            full = (1 << k) - 1
            aut = list(GraphMatcher(G, G).isomorphisms_iter())
            seen = set()
            for S in range(1, full + 1):
                if S in seen:
                    continue
                vertices = [i for i in range(k) if S >> i & 1]
                seen.update(sum(1 << p[i] for i in vertices) for p in aut)
                # The new vertex must have a common neighbour with every
                # non-neighbour. Edges added in completing G-v could only
                # have joined two neighbours of v; remove all such edges.
                if any(not (S & adj[i]) for i in range(k) if not S >> i & 1):
                    continue
                N = [(a & ~S) | (1 << k) if S >> i & 1 else a
                     for i, a in enumerate(adj)] + [S]
                if max(a.bit_count() for a in N) > 5:
                    continue
                if any(not (N[i] >> j & 1 or N[i] & N[j])
                       for i, j in C(range(k + 1), 2)):
                    continue
                if k >= 5 and any(all(not (N[i] >> j & 1) for i, j in C(T, 2))
                                  for T in C(range(k + 1), 6)):
                    continue
                H = nx.empty_graph(k + 1)
                H.add_edges_from((i, j) for i, j in C(range(k + 1), 2)
                                 if N[i] >> j & 1)
                key = (tuple(sorted(a.bit_count() for a in N)),
                       tuple(sorted((N[i] & N[j]).bit_count()
                                    for i, j in C(range(k + 1), 2))))
                if not any(nx.is_isomorphic(H, Q) for Q in out[key]):
                    out[key].append(H)
        hosts = [H for bucket in out.values() for H in bucket]
        print("n", k + 1, "maximal triangle-free hosts with alpha<=5", len(hosts),
              flush=True)
    return hosts

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m -= b

def ordered_maxima(G):
    n = len(G)
    full = (1 << n) - 1
    B = [full ^ (1 << i) ^ sum(1 << j for j in G[i]) for i in range(n)]
    autos = list(GraphMatcher(G, G).isomorphisms_iter())
    order = []
    before = [0] * n
    outer = [0] * n
    maxima = set()

    # With left-to-right prefix growth, 'forbid' lists vertices f already
    # completing a blue a,f,b,e,c,d. Appending e creates new such bans:
    # some c blue to e already has a later blue d, and b<c is blue to e.
    def rec(S, has_later, union_nb, forbid, stab, mask):
        t = len(order)
        if t == n:
            maxima.add(mask)
            return
        cand = full & ~S & ~forbid
        while cand:
            b = cand & -cand
            v = b.bit_length() - 1
            if len(stab) > 1:
                cand &= ~sum(1 << u for u in {p[v] for p in stab})
                sub = [p for p in stab if p[v] == v]
            else:
                cand ^= b
                sub = stab
            eligible = has_later & B[v]
            cut = 0
            if eligible:
                for c in reversed(order):
                    if eligible >> c & 1:
                        cut = before[c]
                        break
            newban = forbid
            for u in bits(cut & B[v]):
                newban |= outer[u]
            before[v] = S
            outer[v] = union_nb & B[v]
            col = sum(1 << i for i, u in enumerate(order) if not B[v] >> u & 1)
            order.append(v)
            rec(S | b, has_later | (S & B[v]), union_nb | B[v], newban, sub,
                mask | (col << (t * (t - 1) // 2)))
            order.pop()
    rec(0, 0, 0, 0, autos, 0)
    return maxima

def edge(i, j):
    i, j = sorted((i, j))
    return 1 << (j * (j - 1) // 2 + i)

def catalogue(n, hosts):
    P = [edge(a,f) | edge(b,f) | edge(b,e) | edge(c,e) | edge(c,d)
         for a,b,c,d,e,f in C(range(n),6)]
    E = [edge(i,j) for i,j in C(range(n),2)]
    by_edge = {e:[p ^ e for p in P if p & e] for e in E}
    maximal = set()
    for G in hosts:
        maxima = ordered_maxima(G)
        assert all(all(m & p for p in P) for m in maxima)
        maximal.update(maxima)
    pending = list(maximal)
    known = set(maximal)
    while pending:
        m = pending.pop()
        for i in bits(m):
            e = 1 << i
            h = m ^ e
            if h not in known and all(h & p for p in by_edge[e]):
                known.add(h)
                pending.append(h)
    print("n", n, "orderable maximal ordered masks", len(maximal),
          "full ordered catalogue", len(known),
          "by red edges", sorted(Counter(m.bit_count() for m in known).items()),
          flush=True)
    return known

hosts11 = maximal_hosts(11)
cat11 = catalogue(11, hosts11)

# Independent coverage test not using maximal graph generation or order DFS:
# the direct clauses and one blocker per catalogue member must be UNSAT.
from pysat.solvers import Solver
def check(n, cat):
    def v(i,j):
        return edge(i,j).bit_length()
    cnf = [[-v(a,b), -v(a,c), -v(b,c)] for a,b,c in C(range(n),3)]
    cnf += [[v(a,f),v(b,f),v(b,e),v(c,e),v(c,d)] for a,b,c,d,e,f in C(range(n),6)]
    with Solver(name='g4', bootstrap_with=cnf) as s:
        for m in cat:
            s.add_clause([-(i+1) if m>>i&1 else i+1 for i in range(n*(n-1)//2)])
        assert not s.solve()
    print("direct CNF after blocking catalogue: UNSAT",flush=True)
check(11, cat11)

# Classify the 11-side masks without testing isomorphism once per order.
# Removing one red edge from an ordered maximal host generates a parent
# for each child; here a fast invariant buckets direct isomorphism tests.
def graphof(m):
    G = nx.empty_graph(11)
    G.add_edges_from((i,j) for i,j in C(range(11),2) if m & edge(i,j))
    return G
buckets = defaultdict(list)
mult = Counter()
for m in sorted(cat11):
    N = [sum(1<<j for j in range(11) if i!=j and m & edge(i,j)) for i in range(11)]
    D = [a.bit_count() for a in N]
    key = tuple(sorted((D[i],tuple(sorted(D[j] for j in bits(N[i]))))
                       for i in range(11)))
    G = graphof(m)
    for rep,H in buckets[key]:
        if nx.is_isomorphic(G,H):
            break
    else:
        rep = m
        buckets[key].append((m,G))
    mult[rep] += 1
print("unordered 11-side cores",len(mult),"by red edges",
      sorted(Counter(m.bit_count() for m in mult).items()),flush=True)
print("11-side representatives, hex masks by increasing (larger endpoint, smaller endpoint):",
      " ".join(format(m,'x') for m in sorted(mult)), flush=True)
print("SHA256 of ordered masks as sorted 7-byte little-endian records:",
      sha256(b''.join(m.to_bytes(7,'little') for m in sorted(cat11))).hexdigest())
```
