```python
from functools import lru_cache
from itertools import product
from time import monotonic

def truth(k, d, e):
    def ranking(i, word):
        gaps = [[] for _ in range(k + 1)]
        for t in range(k):
            gap = min(k, t + 1 - i + word[t % 3])
            gaps[gap].append(2 * t + 1 - i)
        r = gaps[0][:]
        for t in range(k):
            r.append(2 * t + i)
            r.extend(gaps[t + 1])
        return bytes(r)
    return ranking(0, d), ranking(1, e)

def swap(r, j):
    return r[:j] + r[j:j+2][::-1] + r[j+2:]

def name(g):
    return "ab"[g % 2] + str(g // 2 + 1)

def trace(s):
    left = set(s[0])
    out = []
    for t in range(len(s[0])):
        x = next(x for x in s[t % 2] if x in left)
        left.remove(x)
        out.append(x)
    return tuple(out)

def kt(s):
    p, q = s
    return sum(q.index(x) > q.index(y)
               for j, x in enumerate(p) for y in p[j+1:])

def change(s, i, j):
    r = swap(s[i], j)
    return (s[0], r) if i else (r, s[1])

def certificate(kind, k, d, e, moves, repeat=None):
    s = root = truth(k, d, e)
    m = 2 * k
    def utility(tr, i):
        return sum(m - 1 - root[i].index(x) for x in tr[i::2])
    print(kind, "k,d,e =", k, d, e, "Borda =", list(reversed(range(m))))
    print("truth:", *[" ".join(map(name, r)) for r in root], sep="\n")
    states = [s]
    for t, (i, j) in enumerate(moves):
        old = trace(s)
        scores = [utility(old, i)] + [
            utility(trace(change(s, i, h)), i) for h in range(m-1)
        ]
        z = change(s, i, j)
        new = trace(z)
        assert scores[j+1] == max(scores) > scores[0]
        u = next(h for h in range(m) if old[h] != new[h])
        assert u % 2 == i and (old[u], new[u]) == (s[i][j], s[i][j+1])
        print("step", t+1, "agent", i+1, "swap position", j+1,
              "demote/promote", name(old[u]), name(new[u]),
              "KT", (kt(s), kt(z)), "scores[stay,swaps left to right]", scores)
        if kt(z) > kt(s):
            print("  old trace:", " ".join(map(name, old)))
            print("  new trace:", " ".join(map(name, new)))
            print("  opponent's next pick:", name(new[u+1]),
                  "at turn", u+2)
        states.append(z)
        s = z
    if repeat is not None:
        assert states[-1] == states[repeat]
        print("Verified identical full bid vectors at times", repeat, len(moves))
    print(flush=True)

def explore(k, d, e, show_first):
    m = 2*k
    root = truth(k, d, e)
    assert trace(root) == tuple(range(m))
    v, w = (tuple(m-1-r.index(x) for x in range(m)) for r in root)

    @lru_cache(maxsize=4096)
    def pay(p, q):
        taken = bytearray(m)
        a = b = s = t = 0
        for _ in range(k):
            while taken[p[a]]:
                a += 1
            x = p[a]
            taken[x] = 1
            a += 1
            s += v[x]
            while taken[q[b]]:
                b += 1
            y = q[b]
            taken[y] = 1
            b += 1
            t += w[y]
        return s, t

    @lru_cache(maxsize=2048)
    def swaps(r):
        return tuple(swap(r, j) for j in range(m-1))

    active, height, path = {}, {}, []
    edges = increases = sinks = 0
    def visit(s):
        nonlocal edges, increases, sinks
        active[s] = len(path)
        base = pay(*s)
        children = []
        for i in (0, 1):
            p, q = s
            alts = ([(p, r) for r in swaps(q)] if i else
                    [(r, q) for r in swaps(p)])
            scores = [pay(*z)[i] for z in alts]
            best = max(scores)
            if best <= base[i]:
                continue
            opp = s[1-i]
            for j, z in enumerate(alts):
                if scores[j] == best:
                    inc = opp.index(s[i][j]) < opp.index(s[i][j+1])
                    children.append((not inc, i, j, z))
        edges += len(children)
        sinks += not children
        depth = 0
        for not_inc, i, j, z in sorted(children):
            path.append((i, j))
            if not not_inc:
                if show_first and not increases:
                    certificate("FIRST DISTANCE INCREASE", k, d, e, path)
                increases += 1
            if z in active:
                certificate("REACHABLE CYCLE", k, d, e, path, active[z])
                raise SystemExit
            if z not in height:
                visit(z)
            depth = max(depth, 1 + height[z])
            path.pop()
        del active[s]
        height[s] = depth
    visit(root)
    result = len(height), edges, increases, sinks, height[root]
    pay.cache_clear()
    swaps.cache_clear()
    return result

words = list(product(range(3), repeat=3))
start = monotonic()
for k in (6, 7):
    nodes = edges = up = sinks = up_cases = inert = max_depth = max_nodes = 0
    for n, (d, e) in enumerate(product(words, repeat=2), 1):
        nv, ne, nu, ns, depth = explore(k, d, e, up_cases == 0)
        nodes += nv
        edges += ne
        up += nu
        sinks += ns
        up_cases += nu > 0
        inert += ne == 0
        max_depth = max(max_depth, depth)
        max_nodes = max(max_nodes, nv)
        if n % 243 == 0:
            print("k", k, "completed", n, "elapsed seconds",
                  round(monotonic()-start, 1), flush=True)
    print(dict(k=k, cases=n, reachable_profiles_summed=nodes,
               legal_edges_summed=edges, increasing_edges=up,
               cases_with_increase=up_cases, terminal_profiles_summed=sinks,
               truthful_terminal_cases=inert, longest_execution=max_depth,
               largest_graph=max_nodes, cycles=0), flush=True)
```
