```python
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement

# Six bits per part size encode a sorted multiset exactly up to order 32.
# Adding codes takes multiset union: no multiplicity can reach 64.
unit = [0] + [1 << (6 * (s - 1)) for s in range(1, 33)]

def partitions(n, cap):
    if n == 0:
        yield ()
    for s in range(min(n, cap), 0, -1):
        for rest in partitions(n - s, s):
            yield (s,) + rest

def code(parts):
    return sum(unit[s] for s in parts)

def tree_key(params, quotient):
    a, b, c, e, d = params
    adj = [[], []]  # hubs 0 and 1

    def edge(v, w):
        adj[v].append(w)
        adj[w].append(v)

    def arm(v, length):
        for _ in range(length):
            w = len(adj)
            adj.append([])
            edge(v, w)
            v = w
        return v

    distance = d + 1 if quotient else 2*d + 1
    edge(arm(0, distance - 1), 1)
    if not quotient:
        arm(0, 1)
        arm(1, 1)
    scale = 1 if quotient else 2
    tips = [(s, arm(h, scale*s)) for h, s in ((0,a), (0,b), (1,c), (1,e))]
    root = max(tips)[1]

    def orient(v, parent):
        children = tuple(sorted(orient(w, v) for w in adj[v] if w != parent))
        return 1 + sum(k[0] for k in children), children

    return orient(root, -1)

def compute(key):
    # tab[i] contains all closed-size multisets with an open root block of size i.
    tab = ((), {0})
    for j, child in enumerate(key[1]):
        sub, closed = states(child)
        if j == 0:
            # A singleton parent: cut closes the child's root; join adds one to it.
            tab = ((), closed) + sub[1:]
            continue
        new = [set() for _ in range(len(tab) + len(sub) - 1)]
        for i in range(1, len(tab)):
            for x in tab[i]:
                new[i].update(x + y for y in closed)  # cut
            for k in range(1, len(sub)):
                new[i+k].update(x + y for x in tab[i] for y in sub[k])  # join
        tab = tuple(new)
    closed = {x + unit[i] for i in range(1, len(tab)) for x in tab[i]}
    return tab, closed

small_states = lru_cache(maxsize=1024)(compute)

def states(key):
    return small_states(key) if key[0] <= 16 else compute(key)

def parameters(n):
    budget = (n - 4)//2
    pairs = [(a,b) for a in range(1, budget) for b in range(a, budget)
             if a+b <= budget-2]
    for (a,b), (c,e) in combinations_with_replacement(pairs, 2):
        d = budget - a - b - c - e
        if d >= 0:
            yield a,b,c,e,d

def short(parts):
    return "(" + ",".join(str(s) if k == 1 else f"{s}^{k}"
                          for s,k in Counter(parts).items()) + ")"

for n in range(22, 33, 2):
    U = {code(p): p for p in partitions(n, n)}
    Q = {code(p): code(2*s for s in p) for p in partitions(n//2, n//2)}
    total = passed = 0
    hits, rejected = [], []
    best = -1
    for t in parameters(n):
        total += 1
        qkey = tree_key(t, True)
        assert qkey[0] == n//2
        q = states(qkey)[1]
        assert q <= Q.keys()
        if len(q) != len(Q):
            rejected.append({Q[x] for x in Q.keys() - q})
            continue
        passed += 1
        key = tree_key(t, False)
        assert key[0] == n
        support = states(key)[1]
        assert support <= U.keys()
        missing = U.keys() - support
        if missing:
            rejected.append(missing)
        else:
            hits.append(t)
        if len(support) > best:
            best, best_t, best_missing, ties = len(support), t, missing, 1
        elif len(support) == best:
            ties += 1

    print(f"n={n} candidates={total} quotient_CPET={passed} "
          f"full_CPET={len(hits)} p(n)={len(U)}", flush=True)
    if best >= 0:
        sample = sorted((U[x] for x in best_missing), key=lambda p:(len(p),p))[:4]
        print("  best among quotient survivors:", best_t, "support", best,
              "ties", ties, "missing examples", [short(p) for p in sample])
    if hits:
        print("  CPET parameters (a,b,c,e,d):", hits)
        print("  completed types by block count:",
              sorted(Counter(map(len, U.values())).items()))

    # Compact rejection certificate: each count is the number of not-yet-covered
    # candidates for which the displayed upstairs type was certified missing.
    cover = []
    while rejected:
        freq = Counter(x for miss in rejected for x in miss)
        x = min(freq, key=lambda x:(-freq[x], len(U[x]), U[x]))
        cover.append((short(U[x]), freq[x]))
        rejected = [miss for miss in rejected if x not in miss]
    assert sum(k for _, k in cover) + len(hits) == total
    print("  missing-type cover:", cover, flush=True)
```
