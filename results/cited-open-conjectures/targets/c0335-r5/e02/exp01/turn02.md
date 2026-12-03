```python
from collections import Counter
import networkx as nx

# Test the other premise: compare every unlabelled tree against the
# breadth-first greedy tree for its own degree sequence.
S = 10**9

def greedy(p):
    par = [-1]
    for i, a in enumerate(p):
        par.extend([i] * (a + (i == 0)))
    assert len(par) == sum(p) + 2
    return par

def parents(T):
    order = [0]
    parent = {0: -1}
    for v in order:
        for w in T[v]:
            if w != parent[v]:
                parent[w] = v
                order.append(w)
    index = {v: i for i, v in enumerate(order)}
    return [-1] + [index[parent[v]] for v in order[1:]]

def graph(par):
    return nx.Graph((par[i], i) for i in range(1, len(par)))

def multiply(par, x):
    s = x.copy()
    for i in range(len(s)-1, 0, -1):
        s[par[i]] += s[i]
    y = [sum(s[1:])]
    for i in range(1, len(s)):
        y.append(y[par[i]] + s[0] - 2*s[i])
    return y

def bounds(par, k):
    x = [1] * len(par)
    for _ in range(k):
        x = multiply(par, x)
    y = multiply(par, x)
    return (min(S*b//a for a, b in zip(x, y)),
            max(-(-S*b//a) for a, b in zip(x, y)))

def gap(a, b):
    return a[0] - b[1], a[1] - b[0]

counts = Counter()
closest = {}
first_failure = {}
for n in range(4, 19):
    cache = {}
    seen_greedy = set()
    local = Counter()
    for T in nx.nonisomorphic_trees(n):
        p = tuple(sorted((d-1 for _, d in T.degree() if d > 1), reverse=True))
        if p not in cache:
            g = greedy(p)
            cache[p] = g, graph(g), {}
        g, G, gb = cache[p]
        par = parents(T)
        for k in (12, 32, 64):
            if k not in gb:
                gb[k] = bounds(g, k)
            l, u = gap(bounds(par, k), gb[k])
            if l > 0 or u < 0:
                break
            if k == 12 and p not in seen_greedy and nx.is_isomorphic(T, G):
                seen_greedy.add(p)
                break
        if l <= 0 <= u and p in seen_greedy and k == 12:
            local["greedy isomorph"] += 1
            continue
        category = "greedy smaller" if l > 0 else "rival smaller" if u < 0 else "unresolved"
        local[category] += 1
        if category != "greedy smaller":
            c = greedy((p[0],)*((n-2)//p[0]) +
                       (((n-2)%p[0],) if (n-2)%p[0] else ()))
            first_failure.setdefault(category, (n, p, par, l, u,
                "rival minus complete", gap(bounds(par, 64), bounds(c, 64))))
        else:
            label = "beyond cited range" if n > (p[0]+1)**2+1 else "in cited range"
            if label not in closest or l < closest[label][1]:
                if 40 not in gb:
                    gb[40] = bounds(g, 40)
                lo, hi = gap(bounds(par, 40), gb[40])
                if label not in closest or hi < closest[label][1]:
                    closest[label] = (lo, hi, n, p, par)
    assert len(seen_greedy) == len(cache) == local["greedy isomorph"]
    counts.update(local)
    print(n, dict(local), flush=True)

print("Totals:", dict(counts))
print("Narrowest observed gaps by regime; endpoints divided by", S)
for label, result in closest.items():
    print(label, result)
print("Failures:", first_failure)
```
