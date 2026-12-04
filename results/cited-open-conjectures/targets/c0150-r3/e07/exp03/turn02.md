```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product
from math import comb
import networkx as nx

words = sorted(set(permutations((0, 0, 1, 1, 2, 2))))
cores, reps = [], []
for K in nx.nonisomorphic_trees(7):
    if max(dict(K.degree()).values()) > 4:
        continue
    E = tuple(sorted(tuple(sorted(e)) for e in K.edges()))
    autos = [tuple(E.index(tuple(sorted((m[u], m[v])))) for u, v in E)
             for m in nx.isomorphism.GraphMatcher(K, K).isomorphisms_iter()]
    ci = len(cores)
    cuts = []
    for mask in range(1, 128):
        B = {v for v in range(7) if mask >> v & 1}
        if nx.is_connected(K.subgraph(B)):
            cuts.append((sum(4-K.degree(v) for v in B),
                         tuple((u, v) for u in B for v in K[u] if v not in B)))
    cores.append((K, E, cuts))
    reps.extend((ci, w) for w in words
                if all(w <= tuple(w[i] for i in a) for a in autos))
assert len(reps) == 351

def branch_profiles(ci, w, L, cap, labels, codes):
    K, E, cuts = cores[ci]
    length = {(a, b): L+d for (u, v), d in zip(E, w)
              for a, b in ((u, v), (v, u))}
    choices = {}
    for (u, v), ell in length.items():
        side = [v]
        parent = {v: u}
        for a in side:
            for b in K[a]:
                if b != parent[a]:
                    parent[b] = a
                    side.append(b)
        arms = {a: (L,)*(4-K.degree(a)) for a in side}
        base = (len(side) + sum(map(sum, arms.values()))
                + sum(length[a, parent[a]]-1 for a in side[1:]))
        opts = []
        for tail in range(min(ell, cap-base+1)):
            def encode(a, prev):
                paths = arms[a] + ((tail,) if a == v and tail else ())
                return (tuple(sorted(paths)),
                        tuple(sorted((length[a, b], encode(b, a))
                                     for b in K[a] if b != prev and b in arms)))
            code = min(encode(a, -1) for a in side)
            if code not in labels:
                labels[code] = len(codes)
                codes.append(code)
            opts.append((base+tail, labels[code]))
        choices[u, v] = opts

    # Each entry counts the branched complement components before independent
    # truncations of the a pendant paths attached to retained core vertices.
    hist = [Counter() for _ in range(cap+1)]
    for a, cut in cuts:
        opts = [choices[e] for e in cut]
        if any(not t for t in opts) or sum(t[0][0] for t in opts) > cap:
            continue
        for parts in product(*opts):
            s = sum(k for k, _ in parts)
            if s <= cap:
                hist[s][a, tuple(sorted(i for _, i in parts))] += 1
    return [tuple(sorted(row.items())) for row in hist]

def branch_eval(p, q):
    @cache
    def path(t, k):
        return t if not k else (path(t, k-1),)
    @cache
    def expand(code):
        arms, branches = code
        return tuple(sorted([path((), j-1) for j in arms]
                            + [path(expand(c), j-1) for j, c in branches]))
    @cache
    def inv(k):
        return pow(1-pow(q, k, p), -1, p)
    @cache
    def rooted(t):
        a = [1]
        for c in t:
            b, sc = rooted(c)
            h = [x*sc for x in a] + [0]*len(b)
            for i, x in enumerate(a):
                for j, y in enumerate(b, i+1):
                    h[j] -= x*y
            a = [x % p for x in h]
        return a, sum(x*inv(k) for k, x in enumerate(a, 1)) % p
    return lambda c: rooted(expand(c))[1]

witnesses = [
    ((0, (0, 1, 0, 2, 2, 1)), (0, (0, 1, 2, 1, 0, 2))),
    ((3, (0, 1, 0, 1, 2, 2)), (5, (0, 1, 0, 1, 2, 2)))]
points = {
    2: [(100000237, 38236889), (100000237, 4739529)],
    3: [(100000081, 59539180), (100000237, 59385924)],
    4: [(100000213, 88444505), (100000231, 71976884)],
    5: [(100000193, 83325321), (100000393, 26996861)]}

for L in (2, 3, 4, 5):
    cap, n = 10*L+3, 22*L+7
    labels, codes = {}, []
    profiles = [branch_profiles(ci, w, L, cap, labels, codes) for ci, w in reps]
    groups, last_count, changes = [list(range(len(reps)))], comb(len(reps), 2), []
    for s in range(cap+1):
        split = []
        for g in groups:
            buckets = defaultdict(list)
            for i in g:
                buckets[profiles[i][s]].append(i)
            split.extend(b for b in buckets.values() if len(b) > 1)
        groups = split
        count = sum(comb(len(g), 2) for g in groups)
        if count != last_count:
            cross = count - sum(comb(k, 2) for g in groups
                                for k in Counter(reps[i][0] for i in g).values())
            changes.append((s, count, cross))
            last_count = count
    print("L; exact branch-profile changes (s, tied pairs, cross-core tied pairs):", L, changes)
    for k, (ra, rb) in enumerate(witnesses):
        a, b = profiles[reps.index(ra)], profiles[reps.index(rb)]
        s = next(j for j in range(cap+1) if a[j] != b[j])
        delta = Counter(dict(a[s]))
        delta.subtract(dict(b[s]))
        terms = [(coef, free, tuple(codes[i] for i in ids))
                 for (free, ids), coef in delta.items() if coef]
        expected = (10*L+3, 9*L+4)[k]
        print("witness", k, "first unequal exact forest profile:", s,
              "terms (multiplicity difference, free pendant paths, branched components):", terms)
        if s == expected:
            from math import prod
            p, q = points[L][k]
            r = n-s
            assert pow(q, r, p) == 1 and all(pow(q, j, p) != 1 for j in range(1, r))
            ev = branch_eval(p, q)
            d = (-1)**(r-1)*sum(c*prod(ev(t) for t in ts) for c, _, ts in terms) % p
            print("omitted-forest residue difference (r,p,q,delta):", r, p, q, d)
```
