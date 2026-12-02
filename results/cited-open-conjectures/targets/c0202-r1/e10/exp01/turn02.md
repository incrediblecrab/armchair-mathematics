```python
from pathlib import Path
import subprocess
import sys

work = Path("/tmp/necklace39-s6nld0xj")
checker = r'''
import hashlib, json, math, sys
from pathlib import Path
from collections import Counter
import numpy as np

work = Path(sys.argv[1])
n, D = 39, 5
mask = (1 << n) - 1
totals, failures = Counter(), Counter()
pairs, manifest = [], []
previous, accepted = None, 0

def audit_shard(p):
    path = work / f"m{n}-{D}-{p}.bdd"
    raw = path.read_bytes()
    z = np.frombuffer(raw, dtype="<i4")
    nn, dd, pp, root, m = map(int, z[:5])
    assert (nn, dd, pp) == (n, D, p) and len(z) == 5 + 3*m
    v, l, h = z[5:].reshape(m, 3).T
    assert 0 <= root < m and v[0] == v[1] == n
    ids = np.arange(2, m)
    assert np.all((D <= v[2:]) & (v[2:] < n))
    for ch in (l, h):
        assert np.all((0 <= ch[2:]) & (ch[2:] < ids))
        assert np.all(v[ch[2:]] > v[2:])
    cap = np.int64(1) << (n - v.astype(np.int64))
    lo, hi, cnt = (np.zeros(m, dtype=np.int64) for _ in range(3))
    cnt[1] = 1
    for d in range(n-1, D-1, -1):
        I = np.flatnonzero(v == d)
        L, R, half = l[I], h[I], 1 << (n-1-d)
        assert np.all((L != 0) | (R != 0))
        lo[I] = np.where(L != 0, lo[L], half + lo[R])
        hi[I] = np.where(R != 0, half + hi[R] + half-cap[R],
                         hi[L] + half-cap[L])
        cnt[I] = (cnt[L] << (v[L]-d-1)) + (cnt[R] << (v[R]-d-1))
    count = int(cnt[root]) << (int(v[root])-D)
    meta = dict(prefix=p, sha256=hashlib.sha256(raw).hexdigest(),
                nodes=m, accepted=count)
    manifest.append(meta)
    if not count:
        return None

    # A reduced BDD may skip a bit. Such a bit has two identical residuals,
    # but still supplies an actual split of the ordered rank trie.
    def children(I, d):
        return np.where(v[I] == d, l[I], I), np.where(v[I] == d, h[I], I)

    mult = np.zeros(m, dtype=np.int64)
    mult[root] = 1
    layers = {}
    local_splits = 0
    for d in range(D, n):
        I = np.flatnonzero(mult)
        L, R = children(I, d)
        both = (L != 0) & (R != 0)
        half = 1 << (n-1-d)
        # Within this prefix the boundary is (max of 0-child, min of 1-child).
        # The Gray words differ once iff their rank suffixes are complements.
        bad = both & (hi[L] + half-cap[L] + lo[R] != half-1)
        num = int(mult[I[both]].sum())
        totals[n-d] += num
        local_splits += num
        failures[n-d] += int(mult[I[bad]].sum())
        layers[d] = I, L, R, bad
        nxt = np.zeros_like(mult)
        np.add.at(nxt, L, mult[I])
        np.add.at(nxt, R, mult[I])
        nxt[0] = 0
        mult = nxt
    assert local_splits == count-1 and mult[1] == count

    # Expand only subtries containing an actual failing boundary. Multiplicity
    # counts above are independent of this reconstruction of full endpoints.
    marked = np.zeros(m, dtype=bool)
    live, direct = {}, {}
    for d in range(n-1, D-1, -1):
        I, L, R, bad = layers.pop(d)
        M = I[bad | marked[L] | marked[R]]
        live[d], direct[d] = set(map(int, M)), set(map(int, I[bad]))
        marked.fill(False)
        marked[M] = True
    def edges(x, d):
        return (int(l[x]), int(h[x])) if v[x] == d else (x, x)
    def ordinal(t):
        # Number of accepted shard ranks strictly below t, and membership of t.
        acc, x = 0, root
        for d in range(D, n):
            L, R = edges(x, d)
            if (t >> (n-1-d)) & 1:
                acc += int(cnt[L]) << (int(v[L])-d-1)
                x = R
            else:
                x = L
        return acc, x == 1
    def visit(x, d, pref):
        if d == n or x not in live[d]:
            return
        L, R = edges(x, d)
        if x in direct[d]:
            half = 1 << (n-1-d)
            start = pref << (n-d)
            a = start + int(hi[L]) + half-int(cap[L])
            b = start + half + int(lo[R])
            oa, oka = ordinal(a)
            ob, okb = ordinal(b)
            assert oka and okb and ob == oa+1
            pairs.append((a, b, accepted+oa))
        visit(L, d+1, 2*pref)
        visit(R, d+1, 2*pref+1)
    visit(root, D, p)

    base = p << (n-D)
    first = base + int(lo[root])
    last = base + (1 << (n-D)) - int(cap[root]) + int(hi[root])
    assert ordinal(first) == (0, True) and ordinal(last) == (count-1, True)
    meta.update(first=first, last=last)
    return first, last, count

for p in range(1 << (D-1)):
    result = audit_shard(p)
    if result is None:
        continue
    first, last, count = result
    if previous is not None:
        z = previous ^ first
        k = z.bit_length()
        totals[k] += 1
        if z != (1 << k)-1:
            failures[k] += 1
            pairs.append((previous, first, accepted-1))
    previous = last
    accepted += count

burnside = sum(1 << math.gcd(n, s) for s in range(n)) // n - 2
assert accepted == burnside and sum(totals.values()) == accepted-1
assert Counter((a^b).bit_length() for a,b,o in pairs) == +failures
assert len({a for a,b,o in pairs}) == len(pairs)

def rot(w, s):
    return ((w << s) & mask) | (w >> (n-s))
def inverse(w):
    r = 0
    while w:
        r ^= w
        w >>= 1
    return r
def gray(r):
    return r ^ (r >> 1)

# Enumerate the exempt source set from the period definition, without the BDD.
exempt = set()
for d in (3, 13):
    for u in range(1, (1 << d)-1):
        if u.bit_count() & 1:
            w = u * (mask // ((1 << d)-1))
            exempt.add(min(inverse(rot(w,s)) for s in range(n)))

details, types, candidates = [], Counter(), []
for a,b,o in sorted(pairs):
    x,y = gray(a),gray(b)
    assert min(inverse(rot(x,s)) for s in range(n)) == a
    assert min(inverse(rot(y,s)) for s in range(n)) == b
    period = next(s for s in range(1,n+1) if rot(x,s) == x)
    rootweight = (x >> (n-period)).bit_count()
    exc = period < n and rootweight % 2 == 1
    assert exc == (a in exempt)
    dist = [(x ^ rot(y,s)).bit_count() for s in range(n)]
    assert dist[0] != 1
    rec = dict(a=a,b=b,ordinal0=o,word_a=f"{x:039b}",word_b=f"{y:039b}",
               split=(a^b).bit_length(),period=period,rootweight=rootweight,
               exempt=exc,relative_distances=dist)
    details.append(rec)
    types[(period,dist[0],min(dist))] += 1
    if not exc:
        candidates.append(rec)

out = work / "split-audit39.json"
out.write_text(json.dumps(dict(n=n, shards=manifest, accepted=accepted,
                               split_counts=sorted(totals.items()),
                               failure_counts=sorted((+failures).items()),
                               failed_boundaries=details), sort_keys=True,
                          separators=(",",":")) + "\n")
print("ACCEPTED",accepted,"INTERNAL_PAIRS",accepted-1)
print("HIGHEST_DIFFERING_BIT_1_BASED: (k, all boundaries, displayed failures)")
print([(k,totals[k],failures[k]) for k in range(1,n+1)])
print("FAILURES",len(details),"EXEMPT_SOURCES",len(exempt),
      "EXEMPT_WITHOUT_FAILURE",len(exempt-{a for a,b,o in pairs}),
      "NONEXEMPT_FAILURES",len(candidates))
print("COUNTS_BY_(least_period,displayed_distance,graph_distance)",sorted(types.items()))
if candidates:
    print("CANDIDATE",json.dumps(candidates[0]))
elif details:
    print("SMALLEST_EXEMPT_CONTROL",json.dumps(details[0]))
print("AUDIT",out,"SHA256",hashlib.sha256(out.read_bytes()).hexdigest())
'''
path = work / "check_splits.py"
path.write_text(checker)
subprocess.run([sys.executable, str(path), str(work)], check=True)
```
