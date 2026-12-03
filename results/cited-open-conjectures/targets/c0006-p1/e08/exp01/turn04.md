```python
from itertools import combinations
from collections import Counter
from pathlib import Path
from math import comb
import re

def path_edges(a, b, c, d, e, f, g):
    return ((a,g), (b,g), (b,f), (c,f), (c,e), (d,e))

def cycle_edges(a, b, c, d, e):
    return ((a,b), (b,c), (c,d), (d,e), (a,e))

# These ranks are the same after every deletion. An edge occurring in no
# prescribed traversal can always be turned blue, even alongside other flips.
V = range(27)
multiplicity = Counter()
for s in combinations(V, 7):
    multiplicity.update(path_edges(*s))
safe = {e for e in combinations(V, 2) if not multiplicity[e]}
hist = Counter(sum(e in safe for e in cycle_edges(*s)) for s in combinations(V, 5))
assert sum(multiplicity.values()) == 6 * comb(27, 7)
assert sum(hist.values()) == comb(27, 5)
print("Unconditionally safe edges (1-based surviving ranks):",
      sorted((i+1, j+1) for i,j in safe))
print("Five-subsets by number of unconditionally safe cycle edges:", sorted(hist.items()))
print("Five-subsets eligible for an all-locked cycle:", hist[0])

# Compute all 406 initial tests in a single pass over the published mask.
# Bit t of locks[e] means: some AP7 with unique red edge e avoids deletion t.
def initial_test(red):
    V = range(29)
    pairs = list(combinations(V, 2))
    keep = [sum(1 << t for t,p in enumerate(pairs) if v not in p) for v in V]
    for s in combinations(V, 5):
        if all(e in red for e in combinations(s, 2)):
            return None
    bits = {e: (1 << t if e in red else 0) for t,e in enumerate(pairs)}
    locks = [0] * len(pairs)
    for a,b,c,d,e,f,g in combinations(V, 7):
        r = bits[a,g] | bits[b,g] | bits[b,f] | bits[c,f] | bits[c,e] | bits[d,e]
        if not r:
            return None
        if r & (r-1) == 0:
            locks[r.bit_length()-1] |= keep[a]&keep[b]&keep[c]&keep[d]&keep[e]&keep[f]&keep[g]
    bad = 0
    for s in combinations(V, 5):
        es = cycle_edges(*s)
        if all(e in red for e in es):
            # Each lock witness already avoids both endpoints' deletion.
            covered = (1 << len(pairs))-1
            for e in es:
                covered &= locks[bits[e].bit_length()-1]
            bad |= covered
    return [p for t,p in enumerate(pairs) if not (bad >> t) & 1]

# Also recognize a graph6 record supplied as a plain-text task input under
# a generic filename. Do not search other users' directories or use a
# fresh SAT colouring in place of the published one.
cwd = Path.cwd()
roots = [p for p in (cwd/"parsed_graphs", cwd/"ord-ram-num",
                     cwd/"ord-ram-num-main", cwd/"ord-ram-num-master")
         if p.is_dir() and not p.is_symlink()]
files = {p for root in roots for p in root.rglob("*")
         if p.suffix.lower() in {".g6", ".graph6", ".txt", ".dat"}}
if cwd.name.startswith("model-cli-") or cwd.name in {"ord-ram-num", "parsed_graphs"}:
    files.update(p for p in cwd.iterdir() if p.suffix.lower() in
                 {".g6", ".graph6", ".txt", ".dat"})
record = re.compile(rb"(?m)^[ \t]*(?:>>graph6<<)?(\\[?-~]{68})[ \t]*\r?$")
seen = set()
valid = 0
for p in sorted(files):
    if p.is_symlink() or not p.is_file() or p.stat().st_size > 16_000_000:
        continue
    for raw in record.findall(p.read_bytes()):
        if raw in seen or (raw[-1]-63) & 3:
            continue
        seen.add(raw)
        g6bits = [(v-63) >> k & 1 for v in raw[1:] for k in range(5,-1,-1)]
        colorder = [(i,j) for j in range(29) for i in range(j)]
        for red_value in (0,1):
            red = {e for e,b in zip(colorder,g6bits) if b == red_value}
            survivors = initial_test(red)
            if survivors is not None:
                valid += 1
                mask = sum(1 << t for t,e in enumerate(combinations(range(29),2)) if e in red)
                print("Candidate source (provenance matters):", p.relative_to(cwd))
                print("29-vertex red mask:", hex(mask))
                print("Initial survivors:", len(survivors), "zero-based pairs:", survivors)
print("Local 29-vertex graph6 records:", len(seen), "valid seed orientations:", valid)
if not valid:
    print("Published-seed survivor count: not computed (no verified input mask).")
```
