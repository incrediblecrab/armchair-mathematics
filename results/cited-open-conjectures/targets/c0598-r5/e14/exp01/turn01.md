```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from pathlib import Path
import json
import tempfile

E = list(combinations(range(5), 2))
edge_id = {e: i for i, e in enumerate(E)}
perms = []
for p in permutations(range(5)):
    images = [1 << edge_id[tuple(sorted((p[i], p[j])))] for i, j in E]
    row = [0] * 1024
    for m in range(1, 1024):
        b = m & -m
        row[m] = row[m ^ b] | images[b.bit_length() - 1]
    perms.append(row)

def component(A, S, complement=False):
    seen = todo = S & -S
    while todo:
        b = todo & -todo
        todo ^= b
        a = A[b.bit_length() - 1]
        new = S & ~seen & (~a if complement else a)
        seen |= new
        todo |= new
    return seen

def seed(h, w):
    A = [0] * 11
    def edge(u, v):
        A[u] |= 1 << v
        A[v] |= 1 << u
    for i in range(5):
        edge(0, i + 1)
        edge(i + 1, i + 6)
    for k, (i, j) in enumerate(E):
        if not (h >> k) & 1:
            edge(i + 1, j + 1)
        if (w >> k) & 1:
            edge(i + 6, j + 6)
    return A

def has_p6(A):
    def walk(v, avail, remaining):
        choices = A[v] & avail
        if remaining == 1:
            return bool(choices)
        later = avail & ~A[v]
        while choices:
            b = choices & -choices
            choices ^= b
            if walk(b.bit_length() - 1, later, remaining - 1):
                return True
        return False
    allv = (1 << len(A)) - 1
    return any(walk(v, allv ^ (1 << v), 5) for v in range(len(A)))

# For a sixth vertex, tabulate exactly the forbidden contacts on each
# labeled five-set. The key describes its ten internal edges.
bad5 = {}
for p in permutations(range(6)):
    key = contact = 0
    for u, v in zip(p, p[1:]):
        u, v = sorted((u, v))
        if v == 5:
            contact |= 1 << u
        else:
            key |= 1 << edge_id[u, v]
    bad5.setdefault(key, set()).add(contact)

FULL = (1 << 2048) - 1
yes = [sum(1 << m for m in range(2048) if m & (1 << v)) for v in range(11)]
no = [FULL ^ a for a in yes]
sub5 = list(combinations(range(11), 5))
projections = [[(S[i], 1 << S[j], 1 << k) for k, (i, j) in enumerate(E)]
               for S in sub5]

@lru_cache(None)
def banned(idx, key):
    ans = 0
    for m in bad5[key]:
        x = FULL
        for j, v in enumerate(sub5[idx]):
            x &= (yes if m & (1 << j) else no)[v]
        ans |= x
    return ans

def extension_types(A):
    # Every exterior vertex must meet the star; it need not miss the center.
    out = FULL ^ sum(1 << m for m in range(0, 2048, 64))
    for idx, proj in enumerate(projections):
        key = sum(b for u, vbit, b in proj if A[u] & vbit)
        if key in bad5:
            out &= ~banned(idx, key)
    return out

def members(bits):
    while bits:
        b = bits & -bits
        bits ^= b
        yield b.bit_length() - 1

small = []
for n in range(2, 6):
    for S in combinations(range(11), n):
        mask = sum(1 << v for v in S)
        outside_type = FULL
        for v in S:
            outside_type &= no[v]
        small.append((S, mask, outside_type))

def forced_smaller(A, types):
    for S, mask, outside_type in small:
        if types & outside_type:
            continue
        if any(not (mask & ((1 << v) | A[v])) for v in range(11)):
            continue
        if component(A, mask, complement=True) != mask:
            return S
    return None

rows = []
counts = Counter()
family = []
for h in range(1024):
    if any(row[h] < h for row in perms):
        continue
    H = [0] * 5
    for k, (a, b) in enumerate(E):
        if h & (1 << k):
            H[a] |= 1 << b
            H[b] |= 1 << a
    if component(H, 31) != 31:
        continue
    aut = [row for row in perms if row[h] == h]
    # Every unoccupied leaf misses at least one guard in the original
    # graph. We still test whether that leaf actually sees the robber.
    pairs = [(i+1, j+1) for i, j in E
             if (H[i] | H[j] | (1 << i) | (1 << j)) == 31]
    assert pairs
    local = Counter()
    for w in range(1024):
        orbit = {row[w] for row in aut}
        if w != min(orbit):
            continue
        weight = len(orbit)
        local["patterns"] += weight
        counts["seed_orbits"] += 1
        A = seed(h, w)
        if has_p6(A):
            continue
        local["p6free"] += weight
        counts["p6free_orbits"] += 1
        types = extension_types(A)
        smaller = forced_smaller(A, types)
        if smaller is not None:
            counts["forced_smaller_orbits"] += 1
            local["forced_smaller"] += weight
            continue
        options = []
        for i, j in pairs:
            roots = types & no[0] & no[i] & no[j]
            # A named private witness is covered by its open-neighborhood
            # type: adding a false twin cannot introduce an induced P6.
            for v in range(6, 11):
                if not (A[v] & (1 | (1 << i) | (1 << j))):
                    assert roots & (1 << A[v])
            options.append((roots.bit_count(), i, j, roots))
        nroot, i, j, roots = min(options)
        counts["remaining_orbits"] += 1
        counts["root_types"] += nroot
        local["remaining_patterns"] += weight
        rows.append([h, w, weight, i, j, list(members(roots))])
    assert local["patterns"] == 1024
    family.append((h, local["p6free"], local["forced_smaller"],
                   local["remaining_patterns"]))

assert len(family) == 21
outdir = Path(tempfile.mkdtemp(prefix="star5_"))
(outdir / "seeds.json").write_text(json.dumps(rows))
print("center 0; leaves 1..5; matched witnesses 6..10; pair bits lexicographic")
print("complement mask, P6-free patterns, forced-smaller patterns, remaining patterns")
for f in family:
    print(*f)
print("totals:", dict(counts))
print("remaining root counts per seed:", sorted(Counter(len(r[-1]) for r in rows).items()))
print("branch data:", outdir / "seeds.json")
```
