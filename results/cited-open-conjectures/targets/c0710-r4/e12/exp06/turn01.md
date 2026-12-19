```python
from array import array
from functools import lru_cache
from itertools import combinations
from math import isqrt, prod

N = 70
P = (17, 29, 37, 41, 53, 61, 73, 89, 97)
names = ("650-subsets", "325-1261-powers", "square-center")

def mul(z, w):
    a, b = z
    c, d = w
    return a*c - b*d, a*d + b*c

@lru_cache(None)
def gaussian_choices(p, e):
    for a in range(1, isqrt(p) + 1):
        b = isqrt(p - a*a)
        if a*a + b*b == p:
            break
    else:
        raise ValueError(p)
    powers = [(1, 0)]
    for _ in range(e):
        powers.append(mul(powers[-1], (a, b)))
    return tuple(mul(powers[k], (powers[e-k][0], -powers[e-k][1]))
                 for k in range(e+1))

def representations(f):
    S = 2 * prod(p**e for p, e in f)
    zs = [(1, 1)]
    for p, e in f:
        choices = gaussian_choices(p, e)
        zs = [mul(z, w) for z in zs for w in choices]
    pairs = {tuple(sorted((abs(a), abs(b)))) for a, b in zs if abs(a) != abs(b)}
    assert len(pairs) == prod(e+1 for p, e in f)//2
    assert all(0 < x < y and x*x + y*y == S for x, y in pairs)
    return S, pairs

def families():
    for k in range(7):
        for ps in combinations(P, k):
            yield 0, ((5, 2), (13, 1)) + tuple((p, 1) for p in ps)
    for u in range(1, 10):
        for v in range(1, 11-u):
            yield 1, ((5, 2*u), (13, u+v), (97, v))
    for k in range(6):
        for ps in combinations((13,) + P, k):
            yield 2, ((5, 4),) + tuple((p, 2) for p in ps)

# With planted endpoint indices h,h+s, the possible start terms are
# X-(69-s)q,...,X-q,X, where X is the smaller planted square.
X, D, family_id = [], [], bytearray()
norms = [set() for _ in names]
inventory = [[0]*4 for _ in names]  # norms, pairs, admissible gaps, raw starts
buckets = [array("I") for _ in range(251)]
control_generated = False
for tag, factors in families():
    S, pairs = representations(factors)
    assert S not in norms[tag]
    norms[tag].add(S)
    totals = inventory[tag]
    totals[0] += 1
    totals[1] += len(pairs)
    if tag == 2:
        assert isqrt(S//2)**2 == S//2
    for x, y in pairs:
        idx = len(X)
        xx, delta = x*x, y*y-x*x
        X.append(xx)
        D.append(delta)
        family_id.append(tag)
        for s in (range(2, 70, 2) if tag == 2 else range(1, 70)):
            if delta % s:
                continue
            q = delta//s
            buckets[q % len(buckets)].append((idx << 7) | s)
            totals[2] += 1
            totals[3] += 70-s
            if tag == 2 and S == 1250 and q == 24:
                h, rem = divmod(xx-1, q)
                if rem == 0 and 0 <= h <= 69-s and h+s//2 == 26:
                    control_generated = True
assert control_generated
print("inventory (norms, unordered unequal pairs, gaps, starts before dedup):",
      dict(zip(names, inventory)), flush=True)

# Exact square-residue bit sieves; every surviving nonnegative value is
# checked with isqrt. A chunk of <=70 starts uses <=139 consecutive terms.
def sieve_table(m):
    qr = {i*i % m for i in range(m)}
    tile = ((1 << (((139+m-1)//m)*m))-1)//((1 << m)-1)
    return [[tile * sum(1 << i for i in range(m) if (a+q*i) % m in qr)
             for a in range(m)] for q in range(m)]

T64, T63, T65, T11, T17, T19 = map(sieve_table, (64, 63, 65, 11, 17, 19))
lowbits = [(1 << i)-1 for i in range(140)]
hist = [[[0]*71 for _ in range(2)] for _ in range(8)]
best = [[None, None] for _ in range(8)]
control_scored = False

def score(q, r, lo, hi, tags):
    global control_scored
    # Starts are r+t*q. This flag covers all shifts and integer-square
    # scalings of 1+24i, not just the unshifted benchmark.
    scaled = int(q % 24 == 0 and r == q//24 and isqrt(r)**2 == r)
    counts = hist[tags][scaled]
    while lo <= hi:
        K = min(70, hi-lo+1)
        a = r+lo*q
        n = K+69
        mask = (lowbits[n] & T64[q % 64][a % 64] & T63[q % 63][a % 63]
                & T65[q % 65][a % 65] & T11[q % 11][a % 11]
                & T17[q % 17][a % 17] & T19[q % 19][a % 19])
        if a < 0:
            mask &= ~lowbits[min(n, (-a+q-1)//q)]
        hits = 0
        while mask:
            bit = mask & -mask
            value = a + (bit.bit_length()-1)*q
            if isqrt(value)**2 == value:
                hits |= bit
            mask ^= bit
        if tags & 4 and q == 24 and r == 1 and lo <= 0 < lo+K:
            control = (hits >> (-lo)) & lowbits[70]
            assert control.bit_count() == 13 and control & (1 << 26)
            control_scored = True

        # A one-place slide changes the count only when exactly one of
        # the departing and entering terms is a square.
        c = (hits & lowbits[70]).bit_count()
        changes = (hits ^ (hits >> 70)) & lowbits[K-1]
        pos, peak, where = 0, c, 0
        while changes:
            bit = changes & -changes
            nxt = bit.bit_length()
            counts[c] += nxt-pos
            c += -1 if hits & bit else 1
            pos = nxt
            if c > peak:
                peak, where = c, pos
            changes ^= bit
        counts[c] += K-pos
        start = a+where*q
        key = (-peak, q, abs(start), start)
        if best[tags][scaled] is None or key < best[tags][scaled]:
            best[tags][scaled] = key
        lo += K

# Equal (q,r=a mod q) puts all starts on the same integer coordinate
# line. Union its intervals, retaining family membership at intersections.
for bi, bucket in enumerate(buckets):
    rows = []
    for code in bucket:
        idx, s = divmod(code, 128)
        q = D[idx]//s
        hi, r = divmod(X[idx], q)
        rows.append((q, r, hi-(69-s), hi, family_id[idx]))
    rows.sort()
    i = 0
    while i < len(rows):
        q, r, lo, hi, tag = rows[i]
        tags = 1 << tag
        k = i+1
        while k < len(rows):
            qq, rr, l, h, t = rows[k]
            if qq != q or rr != r or l > hi+1:
                break
            hi = max(hi, h)
            tags |= 1 << t
            k += 1
        if tags & (tags-1) == 0:
            score(q, r, lo, hi, tags)
        else:
            events = []
            for j in range(i, k):
                _, _, l, h, t = rows[j]
                events.extend(((l, t, 1), (h+1, t, -1)))
            events.sort()
            active = [0, 0, 0]
            prev = events[0][0]
            for z, t, diff in events:
                if prev < z:
                    membership = sum(1 << u for u in range(3) if active[u])
                    if membership:
                        score(q, r, prev, z-1, membership)
                    prev = z
                active[t] += diff
            assert active == [0, 0, 0]
        i = k
    buckets[bi] = None

assert control_scored

def certificate(a, q):
    out = []
    for i in range(70):
        z = a+i*q
        if z >= 0:
            root = isqrt(z)
            if root*root == z:
                out.append((i, root))
    return out

def origins(a, q, hits, tag):
    out = []
    for k, (i, x) in enumerate(hits):
        for j, y in hits[k+1:]:
            S = x*x+y*y
            if S not in norms[tag]:
                continue
            if tag == 2 and ((i+j) % 2 or isqrt(S//2)**2 != S//2):
                continue
            out.append((S, (i, x), (j, y)))
    return out[:2]

for label, selected in [(name, [m for m in range(1, 8) if m & (1 << tag)])
                        for tag, name in enumerate(names)] + [("UNION", range(1, 8))]:
    dist = [sum(hist[m][b][c] for m in selected for b in range(2)) for c in range(71)]
    print(label, "distinct starts", sum(dist), "histogram",
          {c: v for c, v in enumerate(dist) if v})
    for b in (0, 1):
        keys = [best[m][b] for m in selected if best[m][b] is not None]
        if not keys:
            continue
        negpeak, q, _, a = min(keys)
        hits = certificate(a, q)
        assert len(hits) == -negpeak
        npeak = sum(hist[m][b][-negpeak] for m in selected)
        source = [(names[t], src) for t in range(3)
                  if (label == "UNION" or label == names[t])
                  and (src := origins(a, q, hits, t))]
        assert source
        print("  benchmark-shift/scale:", bool(b), "max:", -negpeak,
              "attainments:", npeak, "(a,q):", (a, q),
              "(index,root):", hits, "source:", source)
print("control (a,q)=(1,24):", certificate(1, 24))
```
