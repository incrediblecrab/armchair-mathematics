```python
from collections import Counter, defaultdict

# Syllables 1,...,5 are the nonidentity elements of S3; 6 is c.
spell = ("", "a", "b", "ab", "ba", "aba", "c")
gen = {"a": 1, "b": 2, "c": 6}
def compose(p, q):
    return tuple(p[i] for i in q)

pgen = {"a": (1, 0, 2), "b": (0, 2, 1)}
def perm(word):
    p = (0, 1, 2)
    for s in word:
        p = compose(p, pgen[s])
    return p

S = [perm(s) for s in spell[:6]]
assert len(set(S)) == 6
table = [[S.index(compose(p, q)) for q in S] for p in S]
inv = [row.index(0) for row in table] + [6]

def push(u, g):
    if not u or (u[-1] == 6) != (g == 6):
        return u + (g,)
    k = 0 if g == 6 else table[u[-1]][g]
    return u[:-1] + ((k,) if k else ())

def mul(u, v):
    for g in v:
        u = push(u, g)
    return u

def subwords(word):
    result = {()}
    for s in word:
        result |= {push(u, gen[s]) for u in result}
    return result

def spelling(u):
    return "".join(spell[g] for g in u)

master = "abac" * 3 + "aba"
V = sorted(subwords(master), key=lambda u: (len(spelling(u)), spelling(u)))
idx = {u: i for i, u in enumerate(V)}
word = list(map(spelling, V))
L = list(map(len, word))
N = len(V)
assert Counter(u.count(6) for u in V) == {0: 6, 1: 36, 2: 180, 3: 900}
I = [{idx[u] for u in subwords(s)} for s in word]
above = [set() for _ in V]
for v, ideal in enumerate(I):
    for u in ideal:
        above[u].add(v)

M = {i for i, u in enumerate(V) if u and u[-1] == 5}
assert M == {i for i, u in enumerate(V)
             if all(len(spelling(push(u, g))) < L[i] for g in (1, 2))}
assert len(M) == 187

inverse = [tuple(inv[g] for g in reversed(u)) for u in V]
down = [set() for _ in V]
up = [set() for _ in V]
for v in range(N):
    for u in range(v):
        t = mul(V[v], inverse[u])
        if not mul(t, t):
            assert L[u] < L[v] and u in I[v]
            down[v].add(u)
            up[u].add(v)

# Strong exchange independently checks every edge, including noncovers.
for v, s in enumerate(word):
    deleted = {idx[mul((), map(gen.__getitem__, s[:k] + s[k+1:]))]
               for k in range(len(s))}
    assert down[v] == deleted and len(deleted) == L[v]

stats = defaultdict(Counter)
examples = {}
for w in sorted(M):
    iw = I[w]
    d = {v: len(down[v]) + len(up[v] & iw) for v in iw}
    assert min(d.values()) == d[w] == L[w]
    pos = {v for v in iw if d[v] > L[w]}
    counts = stats[V[w].count(6)]
    counts["tops"] += 1
    for x in sorted(iw & M):
        counts["pairs"] += 1
        if x in pos:
            counts["positive_at_x"] += 1
            continue
        if not (above[x] & pos):
            counts["zero_everywhere_above_x"] += 1
            continue

        counts["zero_at_x_positive_above"] += 1
        direct = up[x] & pos
        retained = direct & M
        if retained:
            counts["positive_neighbor_in_M"] += 1
        if direct - M:
            counts["positive_neighbor_outside_M"] += 1
        if not retained:
            counts["parabolic_failures"] += 1

        # Exact shortest directed distance to any positive ambient vertex.
        parent = {x: None}
        layer = {x}
        distance = 0
        while not layer & pos:
            following = set()
            for u in sorted(layer):
                for v in up[u] & iw:
                    if v not in parent:
                        parent[v] = u
                        following.add(v)
            assert following
            layer = following
            distance += 1
        counts[f"first_positive_distance_{distance}"] += 1
        assert bool(direct) == (distance == 1)

        kind = (f"unfiltered_failure_distance_{distance}" if not direct else
                "filtered_only_failure" if not retained else
                "mixed_positive_neighbors" if direct - M else "retained_positive_neighbor")
        if kind not in examples:
            z = min(layer & pos)
            path = []
            v = z
            while v is not None:
                path.append(word[v])
                v = parent[v]
            def row(v):
                return (word[v], L[v], len(up[v] & iw), d[v], v in M)
            examples[kind] = {
                "w": word[w], "length_w": L[w], "ideal_size": len(iw),
                "path": path[::-1], "x": row(x), "z": row(z),
                "all_upward_neighbors_of_x": [row(v) for v in sorted(up[x] & iw)]
            }

print("master:", master, "vertices:", N, "ambient edges:", sum(map(len, down)))
total = Counter()
for k in sorted(stats):
    print("c syllables in w:", k, dict(sorted(stats[k].items())))
    total.update(stats[k])
print("TOTAL:", dict(sorted(total.items())))
print("Certificate rows: (reduced word, length, upward count in I_w, ambient degree, in M_J)")
for kind, example in examples.items():
    print(kind, example)
```
