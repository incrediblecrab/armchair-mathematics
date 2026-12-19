```python
from itertools import combinations
from collections import Counter

# 0..5 are rim vertices. 6+2*i+b is (A_i,b), A_i={i,i+2}.
# 18+2*j+b is (B_j,b), B_j={j,j+3}. Rim arithmetic is modulo 6.
V = range(24)
R = range(6)
O = range(6, 24)
names = ["dupA", "dupB"] + [
    f"{kind}:{parity}" for kind in
    ("AA1", "AA2", "AA3", "BB", "AB0", "AB1", "AB2")
    for parity in ("equal", "different")
]
E = [[-1] * 24 for _ in V]  # -1 absent, -2 present, otherwise mask bit
profile = {}
for v in O:
    if v < 18:
        i = (v - 6) // 2
        profile[v] = {i, (i + 2) % 6}
    else:
        j = (v - 18) // 2
        profile[v] = {j, j + 3}

for u, v in combinations(V, 2):
    if v < 6:
        t = -2 if (v-u) in (1, 5) else -1
    elif u < 6:
        t = -2 if u in profile[v] else -1
    else:
        p = (u ^ v) & 1
        if profile[u] == profile[v]:
            t = int(u >= 18)
        elif v < 18:
            d = (v-6)//2 - (u-6)//2
            t = 2 * min(d, 6-d) + p
        elif u >= 18:
            t = 8 + p
        else:
            d = ((v-18)//2 - (u-6)//2) % 3
            t = 10 + 2*d + p
    E[u][v] = E[v][u] = t

def graph(m):
    return [sum(1 << v for v, t in enumerate(row)
                if t == -2 or (t >= 0 and (m >> t) & 1)) for row in E]

def ordered_path(G, S):
    bits = sum(1 << u for u in S)
    sub = {u: G[u] & bits for u in S}
    if sorted(x.bit_count() for x in sub.values()) != [1, 1, 2, 2, 2, 2]:
        return None
    u = next(u for u in S if sub[u].bit_count() == 1)
    path, used = [u], 1 << u
    while nxt := sub[u] & ~used:
        u = nxt.bit_length() - 1
        path.append(u)
        used |= 1 << u
    return tuple(path) if len(path) == 6 else None

# With exactly two outside vertices, only their mutual edge is variable.
# Test all such six-sets at both settings to obtain exact unit constraints.
for q in (0, 1):
    G = graph(0)
    assert not any(ordered_path(G, a+b) for a in combinations(R, 6-q)
                   for b in combinations(O, q))
unit = {}
for val in (0, 1):
    G = graph(65535 * val)
    for x, y in combinations(O, 2):
        t = E[x][y]
        for a in combinations(R, 4):
            path = ordered_path(G, a+(x, y))
            if path:
                unit.setdefault((t, val), path)

print("Bit numbering:", dict(enumerate(names)))
for (t, val), path in sorted(unit.items()):
    print(f"bit {t}={val} gives P6:", path)

todo = [m for m in reversed(range(65536))
        if not any((m >> t) & 1 == val for t, val in unit)]
print("Masks surviving all paths with at most two outside vertices:", len(todo))

ALL = (1 << 24) - 1
def find_path(G):
    def extend(path, available):
        v = path[-1]
        choices = available & G[v]
        later = available & ~G[v]
        while choices:
            bit = choices & -choices
            choices ^= bit
            w = bit.bit_length() - 1
            if len(path) == 5:
                return path + (w,)
            found = extend(path + (w,), later)
            if found:
                return found
    # Rotation and simultaneous bit flip are transitive on each vertex type.
    for s in (0, 6, 18):
        found = extend((s,), ALL ^ (1 << s))
        if found:
            return found

free, survivors, learned = [], [], []
common_dom = set(combinations(V, 3))
dom_hist = Counter()
while todo:
    m = todo.pop()
    G = graph(m)
    path = find_path(G)
    if path:
        assert ordered_path(G, path)
        care = 0
        for u, v in combinations(path, 2):
            if E[u][v] >= 0:
                care |= 1 << E[u][v]
        # All masks agreeing on these bits induce the identical labeled path.
        value = m & care
        before = len(todo)
        todo = [n for n in todo if n & care != value]
        learned.append((care, value, path, 1 + before - len(todo)))
        continue
    free.append(m)
    closed = [adj | (1 << u) for u, adj in enumerate(G)]
    triples = {(u, v, w) for u, v, w in combinations(V, 3)
               if closed[u] | closed[v] | closed[w] == ALL}
    dom_hist[len(triples)] += 1
    common_dom.intersection_update(triples)
    if not triples:
        survivors.append(m)

print("Additional path templates:", len(learned))
for care, value, path, count in learned[:20]:
    print(f"mask & {care:#06x} == {value:#06x}: {path}, newly excluded {count}")
print("P6-free masks:", len(free), "first 32:", [hex(m) for m in free[:32]])
print("Dominating-triple count -> number of P6-free masks:", sorted(dom_hist.items()))
if free:
    print("Triples dominating every P6-free mask:", len(common_dom),
          "first 5:", sorted(common_dom)[:5])
print("P6-free masks without any dominating triple:", len(survivors),
      "first 32:", [hex(m) for m in survivors[:32]])
```
