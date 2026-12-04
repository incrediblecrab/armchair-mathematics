```python
from itertools import combinations
from collections import Counter
from fractions import Fraction
from math import lcm
import time
import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = time.monotonic()
G = nx.from_graph6_bytes(b"OqMB?KO?G@?A?B?@?AO?B")
n = len(G)
assert n == 16 and max(dict(G.degree()).values()) <= 3
assert nx.check_planarity(G)[0] and not any(nx.triangles(G).values())
E = tuple(sorted(tuple(sorted(e)) for e in G.edges()))
autos = list(nx.isomorphism.GraphMatcher(G, G).isomorphisms_iter())
triples = {d for d in combinations(E, 3) if len(set(sum(d, ()))) == 6}
total_triples = len(triples)
hosts = []
while triples:
    d = min(triples)
    orbit = {tuple(sorted(tuple(sorted((f[u], f[v]))) for u, v in d)) for f in autos}
    assert orbit <= triples
    triples -= orbit
    hosts.append((d, len(orbit)))

def matchings(s):
    if not s:
        yield ()
    else:
        for i in range(1, len(s)):
            for rest in matchings(s[1:i] + s[i+1:]):
                yield ((s[0], s[i]),) + rest

def arrangements(H, terminals):
    for m in matchings(terminals):
        # Suppression preserves planarity, even when it creates a parallel edge.
        K = H.copy()
        K.add_edges_from(m)
        if not nx.check_planarity(K)[0]:
            continue
        for j in range(3):
            short = m[:j] + m[j+1:]
            if not any(H.has_edge(*e) for e in short):
                yield (short, m[j])

jobs = []
for d, mult in hosts:
    H = G.copy()
    H.remove_edges_from(d)
    terms = tuple(sorted(sum(d, ())))
    jobs.append((d, mult, H, terms, list(arrangements(H, terms))))
print("core edges, automorphisms, deletion triples, deletion orbits:",
      len(E), len(autos), total_triples, len(hosts))
print("labeled configurations before filtering, legal labeled, legal over deletion representatives:",
      45*total_triples, sum(mult*len(cs) for d,mult,H,t,cs in jobs),
      sum(len(cs) for d,mult,H,t,cs in jobs), flush=True)

counts = Counter()
examples = {}
issues = []

def test_host(d, mult, H, terms, configs):
    masks = [0]
    for v in range(n):
        forbid = sum(1 << u for u in H[v])
        masks += [s | (1 << v) for s in masks if not s & forbid]
    sm = np.array(masks, dtype=np.int64)
    pairs = list(combinations(terms, 2))
    pm = [(1 << u) | (1 << v) for u,v in pairs]
    ix = {e:i for i,e in enumerate(pairs)}
    A = np.vstack((np.ones(len(sm), dtype=np.int8),
                   *[((sm >> v) & 1).astype(np.int8) for v in range(n)]))
    B = np.array([(sm & k) == k for k in pm], dtype=np.int8)
    six = np.array([s.bit_count() == 6 for s in masks])
    rhs = np.array([8] + [3]*n)
    cfg = [(tuple(ix[e] for e in lo), ix[hi]) for lo,hi in configs]
    cache = []

    def certify(group):
        lows = sorted({i for c in group for i in cfg[c][0]})
        highs = sorted({cfg[c][1] for c in group})
        for lo,hi,cert in cache:
            if all(i in lo for i in lows) and all(j in hi for j in highs):
                return cert
        U = np.concatenate((-B[lows], B[highs]), axis=0)
        b = [-1]*len(lows) + [2]*len(highs)
        for cols in (np.flatnonzero(six), np.arange(len(sm))):
            res = linprog(np.zeros(len(cols)), A_eq=A[:,cols], b_eq=rhs,
                          A_ub=U[:,cols], b_ub=b, method="highs-ds")
            if res.status == 2:
                continue
            if not res.success:
                raise RuntimeError(res.message)
            nz = np.flatnonzero(res.x > 0)
            q = [Fraction(float(res.x[j])).limit_denominator(10**8) for j in nz]
            D = lcm(*(x.denominator for x in q))
            supp = [(masks[int(cols[j])], x.numerator*(D//x.denominator))
                    for j,x in zip(nz,q)]
            assert all(w > 0 for s,w in supp) and sum(w for s,w in supp) == 8*D
            assert all(sum(w for s,w in supp if s >> v & 1) == 3*D for v in H)
            overlaps = [sum(w for s,w in supp if s & k == k) for k in pm]
            lo = {i for i,t in enumerate(overlaps) if t >= D}
            hi = {i for i,t in enumerate(overlaps) if t <= 2*D}
            assert set(lows) <= lo and set(highs) <= hi
            cert = (8*D, supp, overlaps)
            cache.append((lo,hi,cert))
            return cert
        return None

    def recurse(group, top):
        if not group:
            return
        cert = certify(group)
        if cert is not None:
            kind = "single distribution for entire host" if top else "after splitting configurations"
            counts[kind] += mult*len(group)
            if kind not in examples:
                c = group[0]
                den, supp, ts = cert
                examples[kind] = (d, configs[c], den, supp,
                                  [ts[i] for i in (*cfg[c][0],cfg[c][1])])
        elif len(group) == 1:
            issues.append((d, configs[group[0]]))
        else:
            mid = len(group)//2
            recurse(group[:mid], False)
            recurse(group[mid:], False)

    recurse(list(range(len(cfg))), True)
    counts["deletion triples finished"] += mult

for j,(d,mult,H,t,cs) in enumerate(jobs):
    if time.monotonic()-start > 260 or issues:
        break
    test_host(d,mult,H,t,cs)
else:
    j = len(jobs)
print("deletion orbits finished:", j, "of", len(jobs))
print("exactly verified counts:", dict(counts))
print("examples (deleted, (short pairs,long pair), denominator, (host mask,numerator) list, overlap numerators):",
      examples)
print("unresolved single configurations:", issues[:5], flush=True)
```
