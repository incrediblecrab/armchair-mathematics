```python
from itertools import combinations, permutations, product
from collections import Counter

# F records rejected single equalities. Look for an induced P6 certificate
# that works for EVERY choice of the double- and triple-equality mask bits.
roles = list(combinations(range(3), 2))
bits = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
pairs = list(combinations(range(6), 2))
need = sum(1 << t for t, (u, v) in enumerate(pairs) if v != u + 1)

def orbit(m):
    return {sum(1 << bits.index(tuple(sorted((p[i], p[j]))))
                for b, (i, j) in enumerate(bits) if m >> b & 1)
            for p in permutations(range(3))}

def rejected(m, i, j):
    return (m >> bits.index(tuple(sorted((i, j))))) & 1

def path(m):
    # A row places one common symbol in selected vertices, at most once
    # per vertex. Cover all ten nonedges; use each pair and slot at most once.
    rows = []
    for assignment in product(range(-1, 3), repeat=6):
        used = 0
        for t, (u, v) in enumerate(pairs):
            i, j = assignment[u], assignment[v]
            if min(i, j) < 0:
                continue
            if rejected(m, i, j) != (v != u + 1):
                break
            used |= 1 << t
        else:
            if used & need:
                for u, i in enumerate(assignment):
                    if i >= 0:
                        used |= 1 << (15 + 3*u + i)
                rows.append((used, assignment))
    rows.sort(key=lambda r: (r[0] & need).bit_count(), reverse=True)
    by = [0]*33
    for h, (s, _) in enumerate(rows):
        for c in range(33):
            if s >> c & 1:
                by[c] |= 1 << h
    conflicts = []
    for s, _ in rows:
        mask = 0
        for c in range(33):
            if s >> c & 1:
                mask |= by[c]
        conflicts.append(mask)

    def visit(left, available):
        if not left:
            return []
        choices = min((available & by[c] for c in range(15) if left >> c & 1),
                      key=int.bit_count)
        while choices:
            bit = choices & -choices
            choices ^= bit
            h = bit.bit_length()-1
            rest = visit(left & ~rows[h][0], available & ~conflicts[h])
            if rest is not None:
                return [h] + rest
        return None

    sol = visit(need, (1 << len(rows))-1)
    if sol is None:
        return None
    triples = [[None]*3 for _ in range(6)]
    for symbol, h in enumerate(sol):
        for v, i in enumerate(rows[h][1]):
            if i >= 0:
                triples[v][i] = symbol
    fresh = iter(range(len(sol), 18))
    triples = [tuple(next(fresh) if x is None else x for x in v) for v in triples]
    assert len(set(triples)) == 6 and all(len(set(v)) == 3 for v in triples)
    for u, v in pairs:
        eq = [(i, j) for i in range(3) for j in range(3)
              if triples[u][i] == triples[v][j]]
        assert len(eq) <= 1
        assert (not eq or not rejected(m, *eq[0])) == (v == u+1)
    return triples

totals = Counter()
for m in range(64):
    orb = orbit(m)
    if m != min(orb):
        continue
    f = [sum(rejected(m, i, j) for j in range(3)) for i in range(3)]
    if 0 in f:
        totals["no safe start"] += len(orb)
        continue
    cert = path(m)
    totals["linear P6" if cert else "unresolved"] += len(orb)
    print("F", m, "orbit", len(orb), "f", f, "P6", cert)
print("Single-equality masks out of 64:", dict(totals))
```
