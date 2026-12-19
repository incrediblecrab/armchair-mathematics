```python
from itertools import permutations, combinations
from collections import Counter
from time import monotonic

start = monotonic()
U = (1 << 256) - 1
words = range(256)
anchor = (0x00, 0xF0)
hit = [sum(1 << x for x in words if x & e) for e in words]
far = [sum(1 << x for x in words if (x ^ y).bit_count() >= 4) for y in words]
low = [sum(1 << x for x in words if not (x & (1 << j))) for j in range(8)]

def xor_permute(s, x):
    while x:
        b = x & -x
        m = low[b.bit_length() - 1]
        s = ((s & m) << b) | ((s >> b) & m)
        x ^= b
    return s

# Full stabilizer of the unordered anchored pair.
nibble = [
    [sum(((x >> i) & 1) << p[i] for i in range(4)) for x in range(16)]
    for p in permutations(range(4))
]
G = [bytes(((h[x >> 4] << 4) | l[x & 15]) ^ t for x in words)
     for h in nibble for l in nibble for t in (0, 0xF0)]
assert len(set(G)) == 1152
least = [min(p[x] for p in G) for x in words]
to_least = [[p for p in G if p[x] == least[x]] for x in words]

def canonical(xs):
    # A lex-smaller image must either beat or match the first word.
    first = xs[0]
    if any(least[x] < first for x in xs):
        return False
    if len(xs) == 1:
        return True
    return not any(tuple(sorted(p[y] for y in xs)) < xs
                   for x in xs if least[x] == first for p in to_least[x])

def coloring(C):
    pairs = [(i, j, C[i] ^ C[j]) for i, j in combinations(range(len(C)), 2)]
    bad = 0
    for d in {d for _, _, d in pairs}:
        bad |= U ^ hit[d]
    vertex = [0] * 7 + list(range(1, len(C) - 6))
    adj = [set() for _ in range(len(C) - 6)]
    for i, j, d in pairs:
        if (bad >> d) & 1:
            a, b = vertex[i], vertex[j]
            if a == b:
                return None
            adj[a].add(b)
            adj[b].add(a)
    col = [-1] * len(adj)
    for i in range(len(adj)):
        if col[i] != -1:
            continue
        col[i] = 0
        stack = [i]
        while stack:
            a = stack.pop()
            for b in adj[a]:
                if col[b] == col[a]:
                    return None
                if col[b] == -1:
                    col[b] = 1 - col[a]
                    stack.append(b)
    result = tuple(col[v] for v in vertex)
    # Independent certificate check directly by projection cardinalities.
    assert all(len({z & d for z in C}) == len(C)
               for i, j, d in pairs if result[i] == result[j])
    return result

stats = Counter()
found = set()

class BothFound(Exception):
    pass

def extras(C, good, pool):
    stats["majorities with >=6 extra candidates"] += 1
    adj = {}
    t = pool
    while t:
        bit = t & -t
        x = bit.bit_length() - 1
        adj[x] = xor_permute(good, x)
        t ^= bit

    def extend(X, P):
        if len(X) >= 6:
            stats[f"{len(X)}-extra completions tested"] += 1
            col = coloring(C + X)
            if col is None:
                return  # Adding a word cannot cure an odd cycle or a loop.
            if len(X) not in found:
                found.add(len(X))
                print("OBSTRUCTION", len(C + X),
                      "words_hex", " ".join(f"{z:02x}" for z in C + X),
                      "colors", "".join(map(str, col)), flush=True)
            if len(found) == 2:
                raise BothFound
            if len(X) == 7:
                return
        need = 7 if 6 in found else 6
        while P and len(X) + P.bit_count() >= need:
            bit = P & -P
            P ^= bit
            x = bit.bit_length() - 1
            extend(X + (x,), P & adj[x])

    extend((), pool)

def majority(xs, good, distant):
    C = anchor + xs
    stats[f"canonical valid prefixes of size {len(C)}"] += 1
    # good contains exactly the differences hitting all current majority masks.
    pool = U
    for u in C:
        pool &= xor_permute(good, u)
    if len(C) == 7:
        if pool.bit_count() >= 6:
            extras(C, good, pool)
        return
    P = pool & distant
    if xs:
        P &= ~((1 << (xs[-1] + 1)) - 1)
    while P:
        bit = P & -P
        P ^= bit
        x = bit.bit_length() - 1
        ds = [x ^ u for u in C]
        ng = good
        for d in ds:
            ng &= hit[d]
        if all((ng >> d) & 1 for d in ds):
            ys = xs + (x,)
            if canonical(ys):
                majority(ys, ng, distant & far[x])

try:
    majority((), hit[0xF0], far[0] & far[0xF0])
    print("Exhausted anchored majority representatives.")
except BothFound:
    print("Stopped after independently verified obstructions at both sizes.")
print("obstructed sizes:", sorted(7 + n for n in found))
print("counts:", dict(sorted(stats.items())))
print("seconds:", round(monotonic() - start, 2))
```
