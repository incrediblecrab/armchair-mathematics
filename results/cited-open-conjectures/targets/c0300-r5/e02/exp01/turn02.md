```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from time import monotonic
import networkx as nx

catalogue = """Gr`HOk
IrAIOOdCo
Kbh?KC_D?D`K
Kr?KQGG@HDAI
M`YQ?E@G?_`O?T@I?
M`hO?EAOPCAGAI@D?
Mbh?KCO?H?_c?dAQ?
Mhe?IC??g`?BBGGP?
Mr?GSHAA?G_QGQCH?
O`HSQ?@_H?A@AA@O?CgCc
O`IQP?@?S@GACGAC?`OCI
O`YO?EAOO_?H?aG@?cOOa
O`YQ?E@G?_?BA_?S_`?@H
O`YS?D@C??_A?RGA?o_PA
O`hO?CA_Q@AOGO?H@AOGQ
O`hS?D??X?A@A_?Q_c??h
ObII?E@G?_?BAC?a?GgHC
Obh?KCO?H?_c?`?C`@?AB
OpT?KC??G`?B@??c`CPAG
Or?GOIAOOO?`?a?PCCO_a
Or_I?KO?G@?BI?@C_P?AH""".split()

# A triple at each vertex specifies its three rows in an eight-row distribution.
triples = [sum(1 << i for i in t) for t in combinations(range(8), 3)]
index = {x:i for i,x in enumerate(triples)}
all56 = (1 << len(triples)) - 1
compatible = [sum(1 << j for j,y in enumerate(triples) if not x & y) for x in triples]

@lru_cache(maxsize=40000)
def support(domain):
    if domain == all56:
        return all56
    ans = 0
    while domain and ans != all56:
        bit = domain & -domain
        ans |= compatible[bit.bit_length()-1]
        domain ^= bit
    return ans

def eight_rows(h, a, b, c, overlap):
    adj = [tuple(h[v]) for v in range(len(h))]
    masks = [all56] * len(h)
    for v, m in ((a, 0b00111000), (b, 0b00000111),
                 (c, {1:0b11001000, 2:0b01011000, 3:0b00111000}[overlap])):
        masks[v] = 1 << index[m]
    visits = 0
    def dfs(ds, queue):
        nonlocal visits
        visits += 1
        if visits > 50000:
            raise TimeoutError
        while queue:
            v = queue.pop()
            allowed = support(ds[v])
            for w in adj[v]:
                new = ds[w] & allowed
                if not new:
                    return None
                if new != ds[w]:
                    ds[w] = new
                    queue.append(w)
        v = min((i for i,d in enumerate(ds) if d & (d-1)),
                key=lambda i:(ds[i].bit_count(),-len(adj[i])), default=None)
        if v is None:
            return [triples[d.bit_length()-1] for d in ds]
        choices = []
        d = ds[v]
        while d:
            bit = d & -d
            options = compatible[bit.bit_length()-1]
            score = sum((ds[w] & options).bit_count() for w in adj[v])
            choices.append((-score, bit))
            d ^= bit
        for _, bit in sorted(choices):
            child = ds.copy()
            child[v] = bit
            sol = dfs(child, [v])
            if sol is not None:
                return sol
        return None

    sol = dfs(masks, [a,b,c])
    if sol is not None:
        assert all(m.bit_count() == 3 for m in sol)
        assert all(not sol[v] & sol[w] for v,w in h.edges())
        assert (sol[a] & sol[c]).bit_count() == overlap
    return sol

def canon(a,b,c,x,z):
    return (a,b,c,x,z) if a<c else (c,b,a,z,x)

counts, orbit_counts, examples = Counter(), Counter(), {}
start = monotonic()
for name in catalogue:
    g = nx.from_graph6_bytes(name.encode())
    autos = list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    seen = set()
    for b in g:
        for a,c in combinations(sorted(g[b]),2):
            for x in sorted(set(g[a])-{b}):
                for z in sorted(set(g[c])-{b}):
                    desc = (a,b,c,x,z)
                    if desc in seen:
                        continue
                    orbit = {canon(*(p[v] for v in desc)) for p in autos}
                    seen.update(orbit)
                    h = g.copy()
                    h.remove_edges_from([(a,x),(c,z)])
                    y, = set(h[a])-{b}
                    w, = set(h[c])-{b}
                    pentagon = h.has_edge(y,w)
                    upper = 2 if pentagon else 3
                    # An intact a-b-c-w-y pentagon forces t <= 2/8, since
                    # selecting a,c excludes both y,w, which cannot coexist.
                    for k in (1,upper):
                        try:
                            sol = eight_rows(h,a,b,c,k)
                            status = "certified" if sol is not None else "no eight-row solution"
                        except TimeoutError:
                            sol, status = None, "node limit"
                        key = (pentagon,k,status)
                        counts[key] += len(orbit)
                        orbit_counts[key] += 1
                        if name == 'IrAIOOdCo' and pentagon and sol is not None:
                            examples.setdefault(k,(name,desc,[f"{m:02x}" for m in sol]))
    assert len(seen) == 12*len(g)
    print("finished", repr(name), "elapsed seconds", round(monotonic()-start,1), flush=True)

print("Middle degree 3; every positive certificate is unchanged on deleting the third edge at b.")
for k in sorted(counts):
    print("(intact pentagon through path, 8t, status):", k,
          "labelled choices", counts[k], "parent-orbits", orbit_counts[k])
print("Pentagonal prism endpoint certificates (graph6, (a,b,c,x,z), row masks by vertex):", examples)
```
