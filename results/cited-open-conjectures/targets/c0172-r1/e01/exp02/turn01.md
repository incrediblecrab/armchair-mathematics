```python
from collections import defaultdict
from functools import lru_cache
from itertools import permutations, product
from time import monotonic
import hashlib
import numpy as np

start = monotonic()
C = range(4)
bit = [1 << x for x in C]
pc = int.bit_count

# Number each joint palette orbit by its lexicographically least (a,b,A,B).
perms = [(p, [sum(bit[p[i]] for i in C if m & bit[i]) for m in range(16)])
         for p in permutations(C)]
orbit, reps, raw = {}, [], defaultdict(list)
for a, b in product(C, repeat=2):
    for A, B in product(range(16), repeat=2):
        if not (A & bit[b] and B & bit[a]):
            continue
        row = (a, b, A, B)
        if row not in orbit:
            i = len(reps)
            reps.append(row)
            for p, pm in perms:
                orbit[p[a], p[b], pm[A], pm[B]] = i
        raw[a, b].append((A, B, orbit[row]))
assert len(orbit) == 1024 and len(reps) == 60
accept = {(d, e): sum(1 << i for i, (_, _, A, B) in enumerate(reps)
                      if pc(A) >= d and pc(B) >= e)
          for d, e in product(range(1, 4), repeat=2)}
seed = sum(1 << i for i in {orbit[a, b, bit[b], bit[a]] for a, b in product(C, repeat=2)})

# rel[k][i][j] is the bitset of output row orbits from two input row orbits.
# k=0: plain, w needs 2; k=1: plain, w needs 3; k=2: centered, w needs 3.
rel = [[[0] * 64 for _ in range(64)] for _ in range(3)]
for b in (0, 1):                       # normalize ONLY the final root colors
    for w in C:
        for A, B, i in raw[0, w]:
            for D, E, j in raw[w, b]:
                U, W, V = A | bit[b], B | D, E | bit[0]
                out = 1 << orbit[0, b, U, V]
                if pc(W) >= 2:
                    rel[0][i][j] |= out
                if pc(W) >= 3:
                    rel[1][i][j] |= out
                if b and w not in (0, b):   # center sees 3 distinct corner colors
                    for z in bit:           # its own color is unrestricted
                        if pc(W | z) >= 3:
                            rel[2][i][j] |= 1 << orbit[0, b, U | z, V | z]

# Apply the Boolean join using eight byte lookups, batched over one operand.
def byte_lut(rows):
    tail = rows.shape[1:]
    rows = rows.reshape((8, 8) + tail)
    out = np.zeros((8, 256) + tail, dtype=np.uint64)
    for h in range(8):
        s = 1 << h
        out[:, s:2*s] = out[:, :s] | rows[:, h:h+1]
    return out

H = np.arange(8)
first = {}
for k, mat in enumerate(np.array(rel, dtype=np.uint64)):
    first[k, False] = byte_lut(mat)
    first[k, True] = byte_lut(mat.T)

@lru_cache(maxsize=512)
def lift(k, swapped, mask):
    ix = np.frombuffer(mask.to_bytes(8, "little"), dtype=np.uint8)
    return byte_lut(np.bitwise_or.reduce(first[k, swapped][H, ix], axis=0))

states, sizes, trees, ids = [], [], [], {}
layers = defaultdict(lambda: defaultdict(list))

def tree_string(i):
    if trees[i] is None:
        return "E"
    c, l, r = trees[i]
    return ("S" if c else "J") + "(" + tree_string(l) + "," + tree_string(r) + ")"

def intern(d, e, mask, n, tree):
    key = d, e, mask
    if key not in ids:
        i = ids[key] = len(states)
        states.append(key)
        sizes.append(n)
        trees.append(tree)
        layers[n][d, e].append(i)
        if not mask & accept[d, e]:
            print("REJECT", n, tree_string(i), "degrees", (d, e),
                  "table", hex(mask), "acceptance_filter", hex(accept[d, e]), flush=True)
            raise SystemExit
    return ids[key]

def products(left, right, k, deadline):
    swapped = len(right) < len(left)
    small, large = (right, left) if swapped else (left, right)
    bs = np.array([states[i][2] for i in large], dtype="<u8").view(np.uint8).reshape(-1, 8).T
    for i in small:
        if monotonic() > deadline:
            raise TimeoutError
        m = lift(k, swapped, states[i][2])
        result = np.bitwise_or.reduce(m[H[:, None], bs], axis=0)
        vals, indices = np.unique(result, return_index=True)
        for val, ix in zip(vals.tolist(), indices.tolist()):
            j = large[ix]
            yield (int(val), j, i) if swapped else (int(val), i, j)

def rule(ld, rd, c):
    d, x = ld
    y, e = rd
    return min(3, d+1+c), min(3, e+1+c), (2 if c else int(x+y >= 3))

# Independent direct check of whole tables, not just of final acceptance.
def direct(i):
    adj = [set(), set()]
    def vertex():
        adj.append(set())
        return len(adj)-1
    def edge(a, b):
        adj[a].add(b)
        adj[b].add(a)
    def build(t, u, v):
        edge(u, v)
        if trees[t] is None:
            return
        c, l, r = trees[t]
        w = vertex()
        build(l, u, w)
        build(r, w, v)
        if c:
            z = vertex()
            for a in (u, w, v):
                edge(z, a)
    build(i, 0, 1)
    assert len(adj) == sizes[i]
    table = 0
    for b in (0, 1):
        for rest in product(C, repeat=len(adj)-2):
            col = (0, b) + rest
            seen = [{col[j] for j in ns} for ns in adj]
            if all(len(seen[j]) >= min(3, len(adj[j])) for j in range(2, len(adj))):
                A, B = (sum(bit[x] for x in s) for s in seen[:2])
                table |= 1 << orbit[0, b, A, B]
    assert states[i] == (min(3, len(adj[0])), min(3, len(adj[1])), table), tree_string(i)

intern(1, 1, seed, 2, None)
ways = {2: 1}
checked = 0
print("n | ordered construction trees | new exact tables at minimum size | min accepting row-orbits", flush=True)
try:
    for n in range(2, 17):
        if n > 2:
            ways[n] = 0
            for c in (0, 1):
                for nl in range(2, n):
                    nr = n + 1 - c - nl
                    if nr < 2:
                        continue
                    ways[n] += ways[nl] * ways[nr]
                    for ld, left in layers[nl].items():
                        for rd, right in layers[nr].items():
                            d, e, k = rule(ld, rd, c)
                            for m, l, r in products(left, right, k, start + 188):
                                intern(d, e, m, n, (c, l, r))
        new = [i for group in layers[n].values() for i in group]
        if n <= 6:
            for i in new:
                direct(i)
                checked += 1
        counts = [pc(states[i][2] & accept[states[i][:2]]) for i in new]
        print(n, ways[n], len(new), min(counts, default=None), flush=True)
except TimeoutError:
    print("SIZE PHASE TIME LIMIT: last fully completed size", n-1, flush=True)

def digest(indices):
    data = "".join(f"{d},{e},{m:015x}\n" for d, e, m in sorted(states[i] for i in indices))
    return hashlib.sha256(data.encode("ascii")).hexdigest()

print("exact tables", len(states), "directly cross-checked", checked,
      "sha256", digest(range(len(states))), flush=True)

# Inclusion is monotone in both child tables at fixed degree pair. Thus it is
# enough for every join of basis members to contain a member of the basis.
def insert_min(B, d, e, mask, get_id):
    group = B[d, e]
    if any((m & mask) == m for m in group):
        return False
    for m in [m for m in group if (m & mask) == mask]:
        del group[m]
    group[mask] = get_id()
    return True

basis = defaultdict(dict)
for i in sorted(range(len(states)), key=lambda i: pc(states[i][2])):
    d, e, mask = states[i]
    insert_min(basis, d, e, mask, lambda: i)

try:
    rounds = 0
    while True:
        old = {key: list(group.values()) for key, group in basis.items()}
        changed = False
        for ld, left in old.items():
            for rd, right in old.items():
                for c in (0, 1):
                    d, e, k = rule(ld, rd, c)
                    for m, l, r in products(left, right, k, start + 265):
                        changed |= insert_min(basis, d, e, m, lambda:
                            intern(d, e, m, sizes[l]+sizes[r]-1+c, (c, l, r)))
        rounds += 1
        if not changed:
            break
    bi = [i for group in basis.values() for i in group.values()]
    assert all(states[i][2] & accept[states[i][:2]] for i in bi)
    print("INDUCTIVE BASIS CLOSED", len(bi), "ordered join checks", 2*len(bi)**2,
          "rounds", rounds, "sha256", digest(bi), flush=True)
    if len(bi) <= 100:
        for d, e, m in sorted(states[i] for i in bi):
            print("basis", d, e, f"{m:015x}", "accepting_orbits", pc(m & accept[d,e]))
except TimeoutError:
    print("basis closure not completed", flush=True)

# Separately distinguish literal closure of the size-16 tables from containment.
finite = defaultdict(list)
for i, (d, e, m) in enumerate(states):
    if sizes[i] <= 16:
        finite[d, e].append(i)
if sum(map(len, finite.values())) <= 4000:
    try:
        witness = None
        for ld, left in finite.items():
            for rd, right in finite.items():
                for c in (0, 1):
                    d, e, k = rule(ld, rd, c)
                    for m, l, r in products(left, right, k, start + 284):
                        j = ids.get((d, e, m))
                        if j is None or sizes[j] > 16:
                            witness = (sizes[l], sizes[r], c, hex(m))
                            break
                    if witness: break
                if witness: break
            if witness: break
        print("literal closure:", "YES" if witness is None else ("NO", witness), flush=True)
    except TimeoutError:
        print("literal closure not completed", flush=True)
```
