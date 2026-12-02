```python
from collections import Counter
from itertools import combinations, permutations, product
import networkx as nx

T = tuple(range(5))
pairs = list(combinations(T, 2))
ALL = (1 << len(pairs)) - 1
def members(s):
    return [v for v in T if s >> v & 1]
def union(xs):
    r = 0
    for x in xs:
        r |= x
    return r
cover = [sum(1 << i for i,(u,v) in enumerate(pairs)
             if s >> u & s >> v & 1) for s in range(32)]
inc = [ALL ^ cover[31 ^ (1 << v)] for v in T]
stars = [s for s in range(32) if s.bit_count() in (2,3)]

# H is the exact induced terminal graph; L is the set of terminal
# witnesses we use. An external star records ALL its terminal neighbors.
jobs = []
for H in nx.graph_atlas_g():
    if len(H) != 5:
        continue
    E = sum(1 << i for i,e in enumerate(pairs) if H.has_edge(*e))
    N = [sum(1 << w for w in H[v]) for v in T]
    aut = []
    for p in permutations(T):
        if all(H.has_edge(u,v) == H.has_edge(p[u],p[v]) for u,v in pairs):
            aut.append(tuple(sum(1 << p[v] for v in members(s)) for s in range(32)))
    eligible = sum(1 << v for v in T if 2 <= H.degree(v) <= 3)
    for L in range(1,32):
        if L & ~eligible or L != min(a[L] for a in aut):
            continue
        need = ALL & ~union(cover[N[v]] for v in members(L))
        jobs.append((H,E,L,need,[a for a in aut if a[L] == L]))

def incidence(H,S):
    G = H.copy()
    for s in S:
        G.add_edges_from((5+s,v) for v in members(s))
    return G

def cores(job):
    H,E,L,need,aut = job
    low = members(L)
    seen, ans = set(), set()
    def rec(S,ext):
        if S in seen:
            return
        seen.add(S)
        # Delete external-external edges and replace each external star
        # by a clique in the plane. H, need, and ext must not cover K5.
        if (E | need | ext) == ALL:
            return
        missing = need & ~ext
        slots = {v:3-H.degree(v)-sum(s >> v & 1 for s in S) for v in low}
        if any((missing & inc[v]).bit_count() > 2*slots[v] for v in low):
            return
        if any(not (need & cover[s] & ~union(cover[t] for t in S if t != s))
               for s in S):
            return
        if not nx.check_planarity(incidence(H,S))[0]:
            return
        if not missing:
            ans.add(min(tuple(sorted(a[s] for s in S)) for a in aut))
            return
        allowed = [s for s in stars if cover[s] & missing
                   and all(slots[v] or not (s >> v & 1) for v in low)]
        choices = min(([s for s in allowed if cover[s] >> i & 1]
                       for i in range(10) if missing >> i & 1), key=len)
        for s in choices:
            rec(tuple(sorted(S+(s,))), ext | cover[s])
    rec((),0)
    return sorted(ans)

work = []
for shard in range(30):
    for job in jobs[shard::30]:
        H,E,L,need,aut = job
        work.extend((H,L,S) for S in cores(job))
print("root orbits, shards, incidence-core orbits:",len(jobs),30,len(work))
print("cores by (#terminal witnesses,#external witnesses):",
      sorted(Counter((L.bit_count(),len(S)) for H,L,S in work).items()),flush=True)

# The only unknown induced-core edges are between external witnesses.
# They form a matching on the witnesses with two terminal neighbors.
def matchings(xs):
    if not xs:
        yield ()
        return
    u,*rest = xs
    yield from matchings(rest)
    for i,v in enumerate(rest):
        for m in matchings(rest[:i]+rest[i+1:]):
            yield ((u,v),)+m

# Enumerate sphere embeddings by adding open ears to a cycle. Every
# intermediate graph is biconnected, so its facial walks are cycles.
def embeddings(G):
    assert nx.is_biconnected(G)
    C = tuple(max(nx.cycle_basis(G),key=len))
    used = set(C)
    def edge(u,v):
        return tuple(sorted((u,v)))
    rem = {edge(u,v) for u,v in G.edges} - {edge(v,C[i-1]) for i,v in enumerate(C)}
    ears = []
    while rem:
        P = next(((u,v) for u,v in sorted(rem) if u in used and v in used),None)
        if P is None:
            D = next(iter(nx.connected_components(G.subgraph(set(G)-used))))
            ends = sorted({v for w in D for v in G[w] if v in used})
            u,v = ends[:2]
            x = min(D & set(G[u]))
            y = min(D & set(G[v]))
            P = (u,*nx.shortest_path(G.subgraph(D),x,y),v)
        ears.append(P)
        used.update(P)
        rem.difference_update(edge(u,v) for u,v in zip(P,P[1:]))
    def split(F,k):
        if k == len(ears):
            yield F
            return
        P = ears[k]
        u,v = P[0],P[-1]
        for j,f in enumerate(F):
            if u not in f or v not in f:
                continue
            i = f.index(u)
            r = f[i:]+f[:i]
            h = r.index(v)
            f1 = r[:h+1]+P[1:-1][::-1]
            f2 = P[:-1]+r[h:]
            yield from split(F[:j]+F[j+1:]+(f1,f2),k+1)
    yield from split((C,C[::-1]),0)

def certificate(G,F,o):
    J = G.copy()
    faces = [F[o]]
    for i,f in enumerate(F):
        if i == o:
            continue
        if len(f) == 3:
            faces.append(f)
        else:
            h = max(J)+1
            J.add_edges_from((h,v) for v in f)
            faces.extend((u,f[(j+1)%len(f)],h) for j,u in enumerate(f))
    assert len(J)-J.number_of_edges()+len(faces) == 2
    darts = Counter((f[i-1],v) for f in faces for i,v in enumerate(f))
    assert darts == Counter((u,v) for u in J for v in J[u])
    print("HIT adjacency:",{v:sorted(J[v]) for v in sorted(J)})
    print("facial walks (outer first):",faces)
    for u,v in pairs:
        w = min(w for w in set(J[u]) & set(J[v]) if 2 <= J.degree(w) <= 3)
        print("pair, witness, full open neighborhood:",(u,v),w,sorted(J[w]))
    print("four-color assignments on terminals satisfying certified inequalities:",
          sum(all(c[u]!=c[v] for u,v in pairs) for c in product(range(4),repeat=5)))

def finish():
    counts = Counter()
    best = Counter()
    for H,L,S in work:
        B = incidence(H,S)
        protected = members(L)+[5+s for s in S]
        # Removing any vertex cannot separate two surviving terminals:
        # all cross-component pairs would need the removed vertex as a
        # witness, adjacent to all >=4 survivors despite its degree cap.
        # Every surviving external vertex still has a terminal neighbor.
        assert nx.is_biconnected(B)
        for m in matchings([5+s for s in S if s.bit_count()==2]):
            G = B.copy()
            G.add_edges_from(m)
            counts["matching choices"] += 1
            if not nx.check_planarity(G)[0]:
                continue
            counts["planar matched cores"] += 1
            for F in embeddings(G):
                counts["sphere embeddings"] += 1
                long = [set(f) for f in F if len(f)>3]
                for o,f in enumerate(F):
                    counts["outer-face choices"] += 1
                    # In a chordless bounded face of length >3, every
                    # corner needs a neighbor inside. One hub suffices;
                    # different core faces have disjoint interiors.
                    excess = sum(max(0,G.degree(v)+sum(v in q for q in long)
                                     -int(len(f)>3 and v in f)-3) for v in protected)
                    best[excess] += 1
                    if excess == 0:
                        certificate(G,F,o)
                        return
    print("completion counts:",dict(counts))
    print("outer choices by total unavoidable witness-degree excess:",sorted(best.items()))
    print("HITS: 0")
finish()
```
