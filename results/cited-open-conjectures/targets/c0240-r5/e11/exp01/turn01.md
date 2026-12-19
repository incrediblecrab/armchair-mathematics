```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random
from tempfile import mkdtemp
from time import monotonic
import numpy as np

start = monotonic()
out = Path(mkdtemp(prefix="translate37-"))
print("Artifact directory:", out, flush=True)
n = 37
M = (1 << n) - 1
U = np.uint64

def rot(b, t):
    return ((b << t) & M) | (b >> (n - t))

def runs(b):
    return (b & ~rot(b, 1)).bit_count()

def hnum(b):
    # H times 2^|B|; all 37 translates are distinct.
    return sum(1 << (b & rot(b, t)).bit_count() for t in range(1, n))

def comps(s, j):
    for cuts in combinations(range(1, s), j - 1):
        p = (0,) + cuts + (s,)
        yield tuple(p[i + 1] - p[i] for i in range(j))

def pc(x):
    if hasattr(np, "bitwise_count"):
        return np.bitwise_count(x)
    x = x - ((x >> 1) & U(0x5555555555555555))
    x = (x & U(0x3333333333333333)) + ((x >> 2) & U(0x3333333333333333))
    x = (x + (x >> 4)) & U(0x0f0f0f0f0f0f0f0f)
    return (x * U(0x0101010101010101)) >> 56

powers = np.array([1 << i for i in range(19)], dtype=np.uint32)

def filter_block(parts, k):
    b = np.concatenate(parts)
    half = np.zeros(len(b), dtype=np.uint32)
    for t in range(1, 19):
        # The final AND with b also discards bits above position 36.
        c = b & ((b << t) | (b >> (37 - t)))
        half += powers[pc(c)]
    return b[3 * half > (1 << k)].tolist()

def scan(k, j):
    gaps = list(comps(37 - k, j))
    prefixes = {}
    count, queued = 0, 0
    block, high = [], []
    for a in comps(k, j):
        rotations = [a[i:] + a[:i] for i in range(j)]
        if a != min(rotations):
            continue
        period = next((i for i in range(1, j) if rotations[i] == a), j)
        if period not in prefixes:
            gs = gaps if period == j else [
                g for g in gaps
                if all(g <= g[i:] + g[:i] for i in range(period, j, period))
            ]
            prefixes[period] = np.cumsum(
                np.asarray(gs, dtype=U), axis=1, dtype=U
            ).T.copy()
        pref = prefixes[period]
        b = np.full(pref.shape[1], (1 << a[0]) - 1, dtype=U)
        offset = a[0]
        for i in range(1, j):
            b |= U((1 << a[i]) - 1) << (pref[i - 1] + U(offset))
            offset += a[i]
        block.append(b)
        count += len(b)
        queued += len(b)
        if queued >= 65536:
            high.extend(filter_block(block, k))
            block, queued = [], 0
    if block:
        high.extend(filter_block(block, k))
    assert j * count == comb(k - 1, j - 1) * comb(36 - k, j - 1)
    return count, high

def affine_total(k):
    fixed = comb(37, k)
    for a in range(2, 37):
        d = next(d for d in range(1, 37) if pow(a, d, 37) == 1)
        fixed += 37 * sum(comb(36 // d, v // d)
                          for v in (k, k - 1) if v % d == 0)
    assert fixed % (37 * 36) == 0
    return fixed // (37 * 36)

reps = {}
scanned = Counter()
all_classes = 0
print("k | translation counts by j | high translations by j | high affine / all affine", flush=True)
for k in range(1, 19):
    raw = set()
    counts, hits = [], []
    for j in range(1, min(5, k) + 1):
        c, h = scan(k, j)
        counts.append(c)
        hits.append(len(h))
        scanned[j] += c
        raw.update(h)
    assert len(raw) == sum(hits)
    accounted = Counter()
    nk = 0
    while raw:
        b = raw.pop()
        pts = [x for x in range(n) if b >> x & 1]
        images = set()
        for a in range(1, n):
            p = [(a * x) % n for x in pts]
            w = sum(1 << x for x in p)
            w |= w << n
            # Every enumerated mask starts with a one. The least rotation
            # also starts with a one, since an even mask can be shifted right.
            rr = [(w >> x) & M for x in p]
            raw.difference_update(rr)
            images.add(min(rr))
        accounted.update(runs(r) for r in images if runs(r) <= 5)
        r = min(images)
        v = hnum(r)
        assert r not in reps and 3 * v > 2 * (1 << k)
        reps[r] = v
        nk += 1
    assert [accounted[j] for j in range(1, len(hits) + 1)] == hits
    total = affine_total(k)
    all_classes += total
    print(k, counts, hits, nk, "/", total, flush=True)

order = sorted(reps, key=lambda b: (b.bit_count(), b))
(out / "survivors.txt").write_text("".join(f"{b} {reps[b]}\n" for b in order))
print("Enumeration complete:", dict(scanned), "high affine:", len(order),
      "all nontrivial affine/complement classes:", all_classes,
      "seconds:", round(monotonic() - start, 2), flush=True)

def setup(b):
    B = [x for x in range(n) if b >> x & 1]
    D = [x for x in range(n) if not (b >> x & 1)]
    # For each translate, store a basis of row functionals vanishing
    # on the columns already assigned. Initially only B is assigned.
    null = [tuple(1 << i for i, x in enumerate(B)
                  if not (b >> ((x - t) % n) & 1)) for t in range(n)]
    touch = {x: [t for t in range(1, n) if b >> ((x - t) % n) & 1] for x in D}
    return B, D, null, touch

def attempt(b, data, trial):
    B, D, initial, touch = data
    k = len(B)
    rng = Random((b << 20) + trial)
    xs = D.copy()
    rng.shuffle(xs)
    null = initial.copy()
    col = [0] * n
    for i, x in enumerate(B):
        col[x] = 1 << i
    for x in xs:
        eq, opened = {}, []
        for t in touch[x]:
            s = null[t]
            if len(s) > 1:
                opened.append((t, s))
                continue
            w, rhs = s[0], 1
            while w:
                p = w.bit_length() - 1
                if p not in eq:
                    eq[p] = (w, rhs)
                    break
                h, a = eq[p]
                w ^= h
                rhs ^= a
            else:
                if rhs:
                    return None
        equations = [(1 << p, *eq[p]) for p in sorted(eq)]
        free = ((1 << k) - 1) ^ sum(e[0] for e in equations)
        dim = k - len(eq)
        seed, sub = rng.getrandbits(k), 0
        for _ in range(min(32, 1 << dim)):
            v = seed ^ sub if dim <= 5 else rng.getrandbits(k)
            sub = (sub - free) & free
            for bit, w, rhs in equations:
                if ((v & w).bit_count() ^ rhs) & 1:
                    v ^= bit
            chosen = []
            for t, s in opened:
                for w in s:
                    if (v & w).bit_count() & 1:
                        chosen.append(w)
                        break
                else:
                    break
            else:
                for (t, s), w in zip(opened, chosen):
                    null[t] = tuple(u ^ w if (u & v).bit_count() & 1 else u
                                    for u in s if u != w)
                col[x] = v
                break
        else:
            return None
    return col

def verify(b, col):
    # Fresh elimination on full translates, not the search's nullspaces.
    B = [x for x in range(n) if b >> x & 1]
    D = [x for x in range(n) if not (b >> x & 1)]
    assert [col[x] for x in B] == [1 << i for i in range(len(B))]
    assert all(0 <= v < 1 << len(B) for v in col)
    dual = [0] * n
    for j, x in enumerate(D):
        dual[x] = 1 << j
        for i, y in enumerate(B):
            if col[x] >> i & 1:
                dual[y] |= 1 << j
    for points, labels in ((B, col), (D, dual)):
        for t in range(n):
            piv = [0] * (len(points) + 1)
            for x in points:
                v = labels[(x + t) % n]
                while v:
                    p = v.bit_length()
                    if not piv[p]:
                        piv[p] = v
                        break
                    v ^= piv[p]
                else:
                    raise AssertionError(("dependent translate", b, len(points), t))

pending = set(order)
used = Counter()
verified = Counter()
sample = None
with (out / "certificates.txt").open("w") as cert:
    for limit in (4, 20, 100, 500):
        for b in order:
            if b not in pending:
                continue
            if monotonic() - start > 275:
                break
            data = setup(b)
            while used[b] < limit:
                trial = used[b]
                used[b] += 1
                col = attempt(b, data, trial)
                if col is not None:
                    verify(b, col)
                    pending.remove(b)
                    k = b.bit_count()
                    verified[k] += 1
                    cert.write(" ".join(map(str, [b] + col)) + "\n")
                    key = (k, -reps[b], b)
                    if sample is None or key > sample[0]:
                        sample = (key, b, col)
                    break
        cert.flush()
        print("Trial limit", limit, "verified", sum(verified.values()),
              "unresolved", len(pending), "seconds", round(monotonic() - start, 2),
              flush=True)
        if not pending or monotonic() - start > 275:
            break

(out / "unresolved.txt").write_text("".join(f"{b} {used[b]}\n" for b in sorted(pending)))
print("Verified by size:", sorted(verified.items()))
print("Independent full ranks checked per side:", n * sum(verified.values()))
print("Unresolved by size:", sorted(Counter(b.bit_count() for b in pending).items()))
print("First unresolved masks:", sorted(pending)[:20])
if sample:
    _, b, col = sample
    print("Explicit upper certificate: B =", [x for x in range(n) if b >> x & 1],
          "mask =", b, "H =", Fraction(reps[b], 1 << b.bit_count()),
          "columns in residue order =", col,
          "exact maximum family size =", 1 << (n - b.bit_count()))
```
