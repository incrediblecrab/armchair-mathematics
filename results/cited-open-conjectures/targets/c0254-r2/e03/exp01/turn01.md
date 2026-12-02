```python
from collections import Counter

def A(offset):
    edges = [(i, j) for i in (1, 2, 3) for j in (4, 5, 6) if (i, j) != (1, 4)]
    return [(u + offset, v + offset) for u, v in edges + [(0, 1), (0, 4)]]

def direct_port(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    rows = [set(), set()]
    for black in range(1, 1 << n, 2):
        loads = [(nb & (black if black >> i & 1 else ~black)).bit_count()
                 for i, nb in enumerate(adj)]
        if max(loads) <= 1:
            rows[loads[0]].add(2 * black.bit_count() - n)
    return tuple(map(sorted, rows))

a = direct_port(7, A(0))
b = direct_port(15, A(1) + A(8) + [(0, 1), (0, 8)])
assert (a, b) == (([], [1]), ([-1], []))
print("Direct black-port rows (load 0, load 1): A =", a, "B =", b)

# Bit OFFSET+d records total imbalance d.  State index is
# 4*(first neighbor black) + 2*(previous black) + (current black).
OFFSET = 40
def extend(state, gadget):
    dest = [0] * 8
    for i, bits in enumerate(state):
        if not bits:
            continue
        first, prev, cur = i >> 2, (i >> 1) & 1, i & 1
        for nxt in (0, 1):
            load = int(prev == cur) + int(nxt == cur)
            if load == 2:
                continue
            if gadget == 0:  # A port must be opposite: vertex + gadget = 0.
                out = bits
            else:
                out = bits << 2 if cur else bits >> 2
                if load == 0:  # B port can also match: vertex + gadget = 0.
                    out |= bits
            dest[4 * first + 2 * cur + nxt] |= out
    return tuple(dest)

def values(bits):
    return tuple(i - OFFSET for i in range(bits.bit_length()) if bits >> i & 1)

init = [0] * 8
for first in (0, 1):
    init[4 * first + 2 + first] = 1 << (OFFSET + 1)  # black root
layer = {tuple(init): (1, 0)}
totals = Counter()
tables = set()
bad = {}
print("cycle length | ordered decorations | M only | F only | both | neither | distinct full tables")
for k in range(1, 18):
    new = {}
    for state, (multiplicity, word) in layer.items():
        for g in (0, 1):
            st = extend(state, g)
            count, rep = new.get(st, (0, 2 * word + g))
            new[st] = (count + multiplicity, rep)
    layer = new
    assert sum(count for count, _ in layer.values()) == 1 << k
    if k < 2:
        continue
    counts, seen = Counter(), set()
    for st, (count, word) in layer.items():
        # Current is now the closing copy of the black root.
        rows = (st[1], st[3] | st[5])
        m = bool((rows[0] | rows[1]) & (1 << (OFFSET + 1)))
        f = bool(rows[0] & (1 << (OFFSET - 1)))
        counts[m, f] += count
        seen.add(rows)
        if not (m or f):
            bad.setdefault(rows, (k + 1, format(word, f"0{k}b").translate(str.maketrans("01", "AB"))))
    tables.update(seen)
    totals.update(counts)
    print(k + 1, 1 << k, counts[1, 0], counts[0, 1], counts[1, 1], counts[0, 0], len(seen))
print("Totals:", dict(totals), "distinct full tables:", len(tables), "missing-state tables:", len(bad))
for rows, rep in list(bad.items())[:20]:
    print("MISSING", rep, tuple(map(values, rows)))
```
