```python
from itertools import combinations

D = (0, 1, 3, 8, 12, 18)
U = tuple(range(8, 24))
FULL = (1 << len(U)) - 1
N = 47

# P_i has quotient ID i. L_i shares that ID on T; otherwise it has ID 31+(i-8).
def line(i):
    i %= 31
    return 31 + i - 8 if i in U else i

def label(v):
    if v >= 31:
        return f"L{v - 31 + 8}"
    return f"P{v}" if v in U else f"X{v}"

def edge(rows, a, b):
    if a != b:
        rows[a] |= 1 << b
        rows[b] |= 1 << a

base = [0] * N
for i in range(31):
    for d in D:
        edge(base, i, line(i - d))

layers = []
for i in U:
    rows = [0] * N
    for neighborhood in ([line(i - d) for d in D], [(d - i) % 31 for d in D]):
        for a, b in combinations(neighborhood, 2):
            edge(rows, a, b)
    layers.append(rows)

def graph(mask):
    rows = base.copy()
    while mask:
        bit = mask & -mask
        mask ^= bit
        rows = [a | b for a, b in zip(rows, layers[bit.bit_length() - 1])]
    return rows

# Count paths up to reversal. Steps must be in lo; chords must be absent in hi.
# Such a witness works for every intermediate mask, not just the two endpoints.
def paths(lo, hi, first_only=False):
    witness = None
    def extend(p, available):
        nonlocal witness
        u = p[-1]
        cand = lo[u] & available
        if len(p) == 6:
            cand &= ~((2 << p[0]) - 1)
            if cand and witness is None:
                witness = p + ((cand & -cand).bit_length() - 1,)
            return cand.bit_count()
        remaining = available & ~(hi[u] | (1 << u))
        count = 0
        while cand:
            bit = cand & -cand
            cand ^= bit
            count += extend(p + (bit.bit_length() - 1,), remaining)
            if first_only and count:
                break
        return count
    total = 0
    for s in range(N):
        total += extend((s,), ((1 << N) - 1) ^ (1 << s))
        if first_only and total:
            break
    return total, witness

top = graph(FULL)
for name, lo, hi in (("empty", base, base), ("full", top, top), ("common", base, top)):
    count, p = paths(lo, hi)
    print(name, "unoriented P7s:", count, "witness:", p and tuple(map(label, p)), flush=True)

certs, survivors = [], []
def cover(on, off, lo, hi):
    _, p = paths(lo, hi, True)
    if p is not None:
        assert len(set(p)) == 7
        for a, b in combinations(range(7), 2):
            if b == a + 1:
                assert lo[p[a]] & (1 << p[b])
            else:
                assert not hi[p[a]] & (1 << p[b])
        certs.append((on, off, p))
        return
    free = FULL ^ (on | off)
    if not free:
        survivors.append(on)
        return
    bit = free & -free
    cover(on, off | bit, lo, graph(FULL ^ (off | bit)))
    cover(on | bit, off, graph(on | bit), hi)

cover(0, 0, base, top)
excluded = sum(1 << (16 - (on | off).bit_count()) for on, off, _ in certs)
assert excluded + len(survivors) == 65536
print("masks with P7:", excluded, "P7-free:", len(survivors), "certificate subcubes:", len(certs))
for on, off, p in certs[:20]:
    print("required on/off:", hex(on), hex(off), "path:", *map(label, p))
print("P7-free masks (first 64, bit j selects i=8+j):", survivors[:64])
```
