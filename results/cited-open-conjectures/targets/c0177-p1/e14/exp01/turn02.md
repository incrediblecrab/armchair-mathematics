```python
from pathlib import Path
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx
import json

# Suppress the five degree-two vertices. The connected cubic kernel may
# have loops or parallel edges. Enumerate it via all possible spanning trees.
def kernels(n):
    seen = set()
    buckets = defaultdict(list)
    for T in nx.nonisomorphic_trees(n):
        if max(dict(T.degree()).values()) > 3:
            continue
        tree = [tuple(sorted(e)) for e in T.edges()]
        stubs = [v for v in range(n) for _ in range(3-T.degree(v))]
        def finish(s, es):
            if s:
                a = s[0]
                for i in range(1,len(s)):
                    if i == 1 or s[i] != s[i-1]:
                        finish(s[1:i]+s[i+1:], es+[(a,s[i])])
                return
            key = tuple(sorted(tree+es))
            if key in seen:
                return
            seen.add(key)
            G = nx.Graph()
            for (u,v),m in Counter(key).items():
                G.add_edge(u,v,m=m)
            h = tuple(sorted((G.has_edge(v,v),tuple(sorted(e["m"] for _,_,e in G.edges(v,data=True)))) for v in G))
            same = nx.algorithms.isomorphism.categorical_edge_match("m",0)
            if not any(nx.is_isomorphic(G,F,edge_match=same) for F in buckets[h]):
                buckets[h].append(G)
        finish(stubs,[])
    return [G for b in buckets.values() for G in b]

def cap_census():
    result = [[5, list(nx.cycle_graph(5).edges())]]
    for n in (2,4,6,8):
        ks = kernels(n)
        before = len(result)
        for G in ks:
            pairs = sorted((min(a,b),max(a,b)) for a,b in G.edges())
            mult = [G[a][b]["m"] for a,b in pairs]
            same = nx.algorithms.isomorphism.categorical_edge_match("m",0)
            maps = {tuple(pairs.index(tuple(sorted((f[a],f[b])))) for a,b in pairs)
                    for f in nx.algorithms.isomorphism.GraphMatcher(G,G,edge_match=same).isomorphisms_iter()}
            @lru_cache(None)
            def choices(i,budget):
                if i == len(pairs):
                    return [()] if budget == 0 else []
                a,b = pairs[i]
                lo = 2 if a == b else 0
                out = []
                for t in combinations_with_replacement(range(lo,budget+1),mult[i]):
                    if sum(t)>budget or t.count(0)>1:
                        continue
                    out.extend((t,)+tail for tail in choices(i+1,budget-sum(t)))
                return out
            seen = set()
            for t in choices(0,5):
                if t in seen:
                    continue
                seen.update(tuple(t[i] for i in f) for f in maps)
                E = []
                z = n
                for (a,b),group in zip(pairs,t):
                    for k in group:
                        p = [a,*range(z,z+k),b]
                        E.extend(zip(p,p[1:]))
                        z += k
                assert z == n+5 and len(set(tuple(sorted(e)) for e in E)) == len(E)
                result.append([z,E])
        print("kernel order, kernels, simple caps:",n,len(ks),len(result)-before,flush=True)
    return result

caps = cap_census()
sizes = Counter(n for n,E in caps)
print("Census:",sizes)
assert [sizes[n] for n in (5,7,9,11,13)] == [1,6,52,536,6374]
Path("strip_caps.json").write_text(json.dumps(caps,separators=(",",":")))
print("Saved",len(caps),"caps; port order is increasing degree-two vertex label.")
```
