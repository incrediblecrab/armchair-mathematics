```python
from collections import Counter, deque
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from random import Random
from tempfile import mkdtemp
from time import monotonic

# A permutation is stored as the 16 bytes of its inverse, on labels 0,...,15.
# Translating its byte values by (i,j) therefore computes (i,j)*g in the
# paper's left-to-right convention.
I = bytes(range(16))
pairs = list(combinations(range(16), 2))
T = [bytes.maketrans(bytes([i, j]), bytes([j, i])) for i, j in pairs]
coreT = [t for (i, j), t in zip(pairs, T) if j < 10]

def sphere3(window):
    ts = [t for (i, j), t in zip(pairs, T) if i in window and j in window]
    seen = front = {I}
    for _ in range(3):
        front = {g.translate(t) for g in front for t in ts} - seen
        seen = seen | front
    return front

def pin(*cycles):
    p = bytearray(I)
    for cyc in cycles:
        for i, j in zip(cyc, cyc[1:] + cyc[:1]):
            p[j-1] = i-1
    return bytes(p)

def right_translate(rows, p):
    return {bytes(q[j] for j in p) for q in rows}

A = sphere3(set(range(8)))
B = sphere3({0, 1, 2, 3, 4, 5, 8, 9})
W = A | B
full = sphere3(set(range(16)))
assert (len(A), len(B), len(A & B), len(W), len(full)) == (1960, 1960, 225, 3695, 218400)
out = Path(mkdtemp(prefix="s16-local-"))
print("window rows per pin:", len(W), "full length-three rows per pin:", len(full), flush=True)

def experiment(label, p, seed):
    rng = Random(seed)
    start = monotonic()
    P = right_translate(W, p)
    R = W | P
    # Sparse Boolean assignment indexed by actual centers, never by orbits.
    # An exterior candidate occurs in only one row: two distinct swaps whose
    # product fixes all six exterior points must both be interior.
    degree = Counter(g.translate(t) for g in sorted(R) for t in coreT)
    print(label, "row union/intersection", len(R), len(W & P),
          "distinct candidates", len(degree) + (120-len(coreT))*len(R), flush=True)

    owner = {}     # ALL occupied odd neighbors in S16, not just listed rows
    selected = {}  # true center -> listed rows it covers
    locked = {I, p}

    def insert(c):
        hit = []
        for t in T:
            g = c.translate(t)
            assert g not in owner
            owner[g] = c
            if g in R:
                hit.append(g)
        selected[c] = hit

    def erase(c):
        assert c not in locked
        for t in T:
            del owner[c.translate(t)]
        return selected.pop(c)

    insert(I)
    insert(p)
    order = sorted(R)
    rng.shuffle(order)
    for g in order:
        if g in owner:
            continue
        choices = [g.translate(t) for t in T]
        rng.shuffle(choices)
        choices.sort(key=lambda c: degree.get(c, 1), reverse=True)
        for c in choices:
            if all(c.translate(t) not in owner for t in T):
                insert(c)
                break

    pending = deque(g for g in order if g not in owner)
    print(label, "after greedy: centers/missing", len(selected), len(pending), flush=True)
    steps = 0
    while pending and steps < 40000 and monotonic()-start < 105:
        g = pending.popleft()
        if g in owner:
            continue
        choices = [g.translate(t) for t in T]
        rng.shuffle(choices)
        best = None
        for c in choices:
            victims = {v for t in T if (v := owner.get(c.translate(t))) is not None}
            if not victims.isdisjoint(locked):
                continue
            delta = sum(len(selected[v]) for v in victims) - degree.get(c, 1)
            key = (delta, len(victims))
            if best is None or key < best[0]:
                best = (key, c, victims)
            if not victims:
                break
        if best is None:
            print(label, "no candidate compatible with the pins for row", g.hex(), flush=True)
            break
        _, c, victims = best
        displaced = [r for v in sorted(victims) for r in erase(v)]
        insert(c)
        pending.extend(r for r in displaced if r not in owner)
        steps += 1

    # Independent certificate check using direct image arrays and literal
    # swaps of positions (left multiplication), not bytes.translate.
    def inverse(c):
        a = bytearray(16)
        for i, j in enumerate(c):
            a[j] = i
        return bytes(a)

    direct_neighbors = set()
    for c in selected:
        a = bytearray(inverse(c))
        assert sorted(a) == list(I)
        assert sum(a[i] > a[j] for i, j in pairs) % 2 == 0
        for i, j in pairs:
            a[i], a[j] = a[j], a[i]
            direct_neighbors.add(bytes(a))
            a[i], a[j] = a[j], a[i]
    assert len(direct_neighbors) == 120 * len(selected)
    assert locked <= selected.keys()
    hits = sum(inverse(g) in direct_neighbors for g in R)
    assert hits == sum(g in owner for g in R)
    del direct_neighbors

    blob = b"".join(sorted(selected))
    path = out / (label + ".inv16")
    path.write_bytes(blob)
    f2 = right_translate(full, p)
    print(label, "repair moves", steps, "verified local hits/required", hits, len(R),
          "centers", len(selected), "distinct odd neighbors", len(owner),
          "full-shell hits at 1,p", len(full.intersection(owner)), len(f2.intersection(owner)),
          "full-shell overlap", len(full & f2), "sha256", sha256(blob).hexdigest(),
          "seed file", str(path), flush=True)

experiment("5", pin((1, 2, 3, 4, 5)), 16051)
experiment("42", pin((1, 2, 3, 4), (5, 6)), 16042)
```
