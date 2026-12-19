```python
from collections import Counter
from itertools import combinations, permutations
from math import factorial
import numpy as np

def gf8mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        if a & 8:
            a ^= 0b1011
        b >>= 1
    return r

I9 = bytes(range(9))
def tab(q):
    return q + bytes(range(len(q), 256))

gens = [
    bytes([x ^ 1 for x in range(8)] + [8]),
    bytes([gf8mul(2, x) for x in range(8)] + [8]),
    bytes([8] + [next(y for y in range(1, 8) if gf8mul(x, y) == 1)
                 for x in range(1, 8)] + [0]),
    bytes([gf8mul(x, x) for x in range(8)] + [8]),
]
M = {I9}
todo = [I9]
gt = list(map(tab, gens))
while todo:
    m = todo.pop()
    for g in gt:
        u = m.translate(g)
        if u not in M:
            M.add(u)
            todo.append(u)
assert len(M) == 1512

# Each Mq in S9 represents one option: for an odd overall labeling,
# prepend (0 1) and use the conjugate left group, leaving q^-1 M q unchanged.
seen, reps, membership = set(), [], {}
for tup in permutations(range(9)):
    q = bytes(tup)
    if q in seen:
        continue
    bit = 1 << len(reps)
    reps.append(q)
    iq = [q.index(i) for i in I9]
    qt = tab(q)
    for m in M:
        mq = m.translate(qt)
        seen.add(mq)
        n = bytes(mq[i] for i in iq)
        membership[n] = membership.get(n, 0) | bit
assert len(reps) == 240 and len(seen) == factorial(9)
del seen
ALL = (1 << len(reps)) - 1

linear = []
for a in range(1, 16):
    for b in range(1, 16):
        if b == a:
            continue
        s = [0, a, b, a ^ b]
        for c in range(1, 16):
            if c in s:
                continue
            u = s + [i ^ c for i in s]
            for d in range(1, 16):
                if d not in u:
                    linear.append(u + [i ^ d for i in u])
H = (np.array(linear, np.uint8)[:, None, :] ^
     np.arange(16, dtype=np.uint8)[None, :, None]).reshape(-1, 16)
assert H.shape == (322560, 16)
I = list(range(16))
P = []
for a, b, c in combinations(I, 3):
    for x, y in [(b, c), (c, b)]:
        p = I.copy()
        p[a], p[x], p[y] = x, y, a
        P.append(p)
for a, b, c, d in combinations(I, 4):
    for x, y, z in [(b, c, d), (c, b, d), (d, b, c)]:
        p = I.copy()
        p[a], p[x], p[y], p[z] = x, a, z, y
        P.append(p)
P = np.array(P, dtype=np.uint8)
assert len(P) == 6580

def key(rows, V):
    k = np.zeros(len(rows), dtype=np.uint32)
    for v in V:
        k = (k << 4) | rows[:, v]
    return k

def posmask(V):
    return sum(1 << v for v in V)

# Ordering V only relabels the seven left-fixed points. The two permitted
# choices of M absorb any parity change. Screen once per unordered H-orbit.
covered = set()
all_fibers = dead_fibers = 0
for V in combinations(I, 7):
    if posmask(V) in covered:
        continue
    W = [v for v in I if v not in V]
    idx = np.zeros(16, dtype=np.uint8)
    idx[W] = np.arange(9)
    orbit = np.zeros(len(H), dtype=np.uint16)
    for v in V:
        orbit |= np.left_shift(np.uint16(1), H[:, v].astype(np.uint16))
    orbit = np.unique(orbit)
    covered.update(map(int, orbit))

    hk, pk = key(H, V), key(P, V)
    hv = np.flatnonzero(hk == key(np.array([I], np.uint8), V)[0])
    fibers, rem = divmod(len(orbit) * factorial(7) * len(hv), len(H))
    assert not rem
    all_fibers += fibers
    eligible = ALL
    for j in hv:
        eligible &= membership.get(idx[H[j, W]].tobytes(), 0)

    # In image coordinates, a forbidden difference occurs iff p = n h
    # for n in q^-1 M q fixing V. This requires and suffices to check
    # h|V = p|V and n = p h^-1 on the nine remaining points.
    order = np.argsort(hk)
    sorted_h = hk[order]
    lo = np.searchsorted(sorted_h, pk, side="left")
    hi = np.searchsorted(sorted_h, pk, side="right")
    witness = {}
    for i in np.flatnonzero(hi > lo):
        for j in order[lo[i]:hi[i]]:
            ih = np.argsort(H[j])
            n = idx[ih[P[i, W]]].tobytes()
            if n not in witness and membership.get(n, 0) & eligible:
                witness[n] = (int(i), int(j))

    live = eligible
    counts = [0] * len(reps)
    for n in witness:
        bits = membership[n] & eligible
        live &= ~bits
        while bits:
            b = bits & -bits
            counts[b.bit_length() - 1] += 1
            bits ^= b
    hist = Counter(counts[k] for k in range(len(reps)) if eligible >> k & 1)
    if not live:
        dead_fibers += fibers
    print("V", V, "set_orbit", len(orbit), "|H_V|", len(hv),
          "ordered_fibers", fibers, "eligible", eligible.bit_count(),
          "survive", live.bit_count(), "distinct_bad_n_hist", sorted(hist.items()),
          flush=True)
    if not live and eligible:
        # A reproducible compressed certificate: n, p, h, and number of
        # remaining options eliminated, greedily covering the eligible mask.
        left = eligible
        cert = []
        while left:
            n = max(sorted(witness), key=lambda k: (membership[k] & left).bit_count())
            i, j = witness[n]
            killed = (membership[n] & left).bit_count()
            assert killed
            cert.append((n.hex(), P[i].tobytes().hex(), H[j].tobytes().hex(), killed))
            left &= ~membership[n]
        print("cover_size", len(cert), "first_three_(n,p,h,newly_killed)", cert[:3],
              flush=True)
assert len(covered) == 11440 and all_fibers == 205
print("TOTAL ordered fibers", all_fibers, "empty after internal screen", dead_fibers)
```
