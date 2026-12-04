```python
from collections import defaultdict
from functools import lru_cache
from math import comb, isqrt
from itertools import groupby
from time import monotonic
import numpy as np

n, mid = 8278, 4139
free = set(range(286, 2069)) | set(range(2072, 4001))
assert len(free) == 3712
states = [frozenset()]
start = monotonic()

def columns(p, ks):
    a, h = divmod(n, p)
    out = []
    for k in ks:
        b, u = divmod(k, p)
        w = (-1)**k * comb(a, b) * comb(h, u) % p
        out.append(tuple(w * pow(n-2*k, j, p) % p for j in range(4)))
    return out

def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

def odd_table(cols, p, sign):
    y = np.zeros(1, np.int32)
    z = np.zeros(1, np.int32)
    L = np.zeros(1, np.uint16)
    R = np.zeros(1, np.uint16)
    for i, (_, c, _, d) in enumerate(cols):
        c, d = c*sign, d*sign
        y = np.concatenate((y, (y+c)%p, (y-c)%p))
        z = np.concatenate((z, (z+d)%p, (z-d)%p))
        L, R = (np.concatenate((L, L | (1 << i), L)),
                np.concatenate((R, R, R | (1 << i))))
    return y*p+z, L, R

def even_table(cols, p, sign):
    e, f = [0], [0]
    for c, _, d, _ in cols:
        e += [(x+c)%p for x in e]
        f += [(x+d)%p for x in f]
    full = len(e)-1
    @lru_cache(maxsize=384)
    def table(nz):
        tab = {}
        avail = full ^ nz
        s = avail
        while True:
            key = ((sign*(e[nz]+2*e[s]) % p)*p
                   + sign*(f[nz]+2*f[s]) % p)
            if key in tab:
                tab[key].append(s)
            else:
                tab[key] = [s]
            if not s:
                return tab
            s = (s-1) & avail
    return table

def large_zero_join(p, ks):
    cols = columns(p, ks)
    cut = len(ks)//2
    A, B = cols[:cut], cols[cut:]
    ak, al, ar = odd_table(A, p, 1)
    bk, bl, br = odd_table(B, p, -1)
    perm = np.argsort(ak)
    ak, al, ar = ak[perm], al[perm], ar[perm]
    E, H = even_table(A, p, 1), even_table(B, p, -1)

    @lru_cache(maxsize=32768)
    def completions(na, nb):
        T, U = E(na), H(nb)
        return tuple(sa | (sb << cut) for key in T.keys() & U.keys()
                     for sa in T[key] for sb in U[key])

    result = []
    hits = 0
    for offset in range(0, len(bk), 100000):
        sl = slice(offset, offset+100000)
        lo = np.searchsorted(ak, bk[sl])
        hi = np.searchsorted(ak, bk[sl], side="right")
        hits += int((hi-lo).sum())
        for j in np.flatnonzero(hi != lo):
            v = offset+int(j)
            l2, r2 = int(bl[v]), int(br[v])
            for i in range(int(lo[j]), int(hi[j])):
                l1, r1 = int(al[i]), int(ar[i])
                for equal in completions(l1 | r1, l2 | r2):
                    result.append((equal | l1 | (l2 << cut),
                                   equal | r1 | (r2 << cut)))
    print("large join", p, "new pairs", len(ks), "odd matches", hits,
          "four-row matches", len(result), flush=True)
    return result

def unpack(ks, L, R):
    return frozenset([ks[i] for i in indices(L)] + [n-ks[i] for i in indices(R)])

def small_join(p, ks, targets):
    cols = columns(p, ks)
    N = 1 << len(ks)
    rows = np.zeros((4,N), dtype=np.int16)
    for i, col in enumerate(cols):
        s = 1 << i
        for j in range(4):
            rows[j,s:2*s] = (rows[j,:s]+col[j]) % p
    def pack(parts):
        key = parts[0].astype(np.int64)
        for part in parts[1:]:
            key = key*p + part
        return key
    # Match left+right+old=0. The stored right key is minus its
    # reflected contribution; the lookup key is left+old.
    right = pack([(-rows[j])%p if j%2 == 0 else rows[j] for j in range(4)])
    perm = np.argsort(right)
    right = right[perm]
    result = {}
    for target in targets:
        key = pack([(rows[j]+target[j])%p for j in range(4)])
        lo = np.searchsorted(right, key)
        hi = np.searchsorted(right, key, side="right")
        result[target] = [unpack(ks, int(i), int(perm[j]))
                          for i in np.flatnonzero(hi != lo)
                          for j in range(int(lo[i]), int(hi[i]))]
    return result

bands = {}
for p in range(n//3+1, n):
    if any(p%d == 0 for d in range(2, isqrt(p)+1)):
        continue
    a, h = divmod(n, p)
    if h >= 3:
        bands[p] = {k for b in range(a+1)
                    for k in range(b*p, min(mid, b*p+h+1))}

p = 3989
ks = sorted(free & bands[p])
assert len(ks) == 27
states = [unpack(ks, L, R) for L, R in large_zero_join(p, ks)]
assert frozenset() in states and len(states) == len(set(states))
free.difference_update(ks)
used = {p}

while monotonic()-start < 215:
    todo = [(len(band & free), -ell) for ell, band in bands.items()
            if ell not in used and band & free]
    if not todo:
        break
    m, neg = min(todo)
    p = -neg
    ks = sorted(bands[p] & free)
    if m > 22:
        break
    group = defaultdict(list)
    old_layers = sorted(set().union(*states) &
                        (bands[p] | {n-k for k in bands[p]}))
    cs = dict(zip(old_layers, columns(p, old_layers)))
    for old in states:
        active = old & cs.keys()
        group[tuple(sum(cs[k][j] for k in active)%p for j in range(4))].append(old)
    if (1 << m)*len(group) > 160_000_000:
        print("deferred:", p, "new pairs", m, "old signatures", len(group))
        break
    ext = small_join(p, ks, group)
    states = [old | add for v, olds in group.items() for old in olds for add in ext[v]]
    assert frozenset() in states
    free.difference_update(ks)
    used.add(p)
    print("join", p, "new pairs", m, "old signatures", len(group),
          "consistent assignments", len(states), "free", len(free), flush=True)

def runs(vals):
    return [(g[0],g[-1]) for _, it in groupby(enumerate(sorted(vals)), lambda z:z[1]-z[0])
            for g in [[v for _,v in it]]]
print("unassigned pair intervals:", runs(free))
print("nonzero assigned layers possible:", runs(set().union(*states)))
print("assigned states:",len(states), "seconds:",round(monotonic()-start,1))
print("next:",sorted((len(b&free),ell) for ell,b in bands.items()
                     if ell not in used and b&free)[:10])
```
