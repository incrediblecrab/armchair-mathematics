```python
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
from shutil import disk_usage
from tempfile import TemporaryDirectory
from time import monotonic
import sys
import numpy as np

start = monotonic()
lib = Path("ps32-b66hxf9c/centroid32.py")
assert lib.is_file(), "The turn-2 generator is not present in this workspace"
assert sha256(lib.read_bytes()).hexdigest() == "a752bf83dfdcc7346c383516af913ff6fddee56563e7e543a5da38d01175ac8e"
sys.path.insert(0, str(lib.parent.resolve()))
import centroid32 as c

# A complete leaf-count stratum can be cleared against the rest of order 32.
# At a primitive 31st root zeta, only forests of component sizes (31,1)
# contribute to [(1-q^31) S_T](zeta). They are precisely the leaf-edge
# deletions, each with 30 retained edges. The value is L/(1-zeta).
# Thus equal S_T forces equal L, regardless of the centroid class or profile.

# A rooted limb's leaves after attachment are its vertices with no children,
# exactly the occurrences of "10" in the balanced binary encoding.
leaves = [None]
freq = [None]
for k in range(1, 17):
    word = c.code[k]
    v = np.zeros(len(word), dtype=np.uint8)
    for shift in range(2*k-1):
        v += ((word >> shift) & 3) == 2
    leaves.append(v)
    freq.append(Counter(dict((int(l), int(n)) for l, n in
                             zip(*np.unique(v, return_counts=True)))))

# Independent census by leaf count. For the multiset generating function
# H(x,y)=prod (1-x^k y^l)^(-r[k,l]), take x H'/H and compare coefficients.
logder = [Counter() for _ in range(32)]
for k in range(1, 16):
    for l, multiplicity in freq[k].items():
        for j in range(1, 31//k+1):
            logder[j*k][j*l] += k*multiplicity
forest = [Counter({0: 1})]
for n in range(1, 32):
    v = Counter()
    for d in range(1, n+1):
        for i, x in logder[d].items():
            for j, y in forest[n-d].items():
                v[i+j] += x*y
    assert all(x % n == 0 for x in v.values())
    forest.append(Counter({i: x//n for i, x in v.items()}))
U = forest[31]
B = Counter()
for l, n in freq[16].items():
    B[2*l] += comb(n+1, 2)
    for m, r in freq[16].items():
        if l < m:
            B[l+m] += n*r
assert (sum(U.values()), sum(B.values())) == (82270184950, 27702225271)
all_l = U+B
print("leaf count: (unique-centroid, two-centroid)",
      {l: (U[l], B[l]) for l in sorted(all_l)}, flush=True)

# Pool whole strata of both kinds. Bound transient disk use independently
# of the machine's total free space; no full-census residue file is needed.
cap = min(180_000_000, disk_usage(lib.parent).free//(32*8))
selected = set()
expected = 0
for l in sorted(all_l, key=lambda l: (all_l[l], l)):
    if expected+all_l[l] <= cap:
        selected.add(l)
        expected += all_l[l]
assert selected
print("selected leaf counts:", sorted(selected), "expected pooled trees:", expected,
      "temporary bytes:", 8*expected, flush=True)

@lru_cache(maxsize=32)
def groups(part):
    if part == (16,):
        ls = leaves[16]
    else:
        n = c.count(part)
        ls = np.empty(n, dtype=np.uint8)
        for i in range(0, n, 8192):
            ranks = np.arange(i, min(i+8192, n), dtype=np.int64)
            ids = c.decode(part, ranks)
            z = np.zeros(len(ranks), dtype=np.uint8)
            for k, r in zip(part, ids):
                z += leaves[k][r]
            ls[i:i+len(z)] = z
    return {int(l): np.flatnonzero(ls == l).astype(np.int32) for l in np.unique(ls)}

@lru_cache(maxsize=24)
def features(part, l, lo, hi):
    ranks = groups(part)[l][lo:hi]
    if part == (16,):
        return ranks, ranks, ranks, tuple(f[16][ranks].astype(c.U) for f in c.F)
    ids = c.decode(part, ranks)
    m = part.count(1)
    polys = []
    for f, s, w in zip(c.F, c.S, c.W):
        lp = np.array([(-1)**i*comb(m, i)*pow(w[1], m-i, c.P) % c.P
                       for i in range(m+1)], dtype=c.U)
        x = np.broadcast_to(lp, (len(ranks), m+1))
        for k, r in zip(part[m:], ids[m:]):
            h = np.column_stack((s[k][r], c.P-f[k][r])).astype(c.U)
            y = np.zeros((len(ranks), x.shape[1]+k), dtype=c.U)
            for i in range(k+1):
                y[:, i:i+x.shape[1]] += h[:, i, None]*x
            x = y % c.P
        polys.append(x)
    return ranks, ids[0], ids[-1], tuple(polys)

def blocks():
    for pid in [-1, *range(len(c.profiles))]:
        bic = pid == -1
        a, b = ((16,), (16,)) if bic else c.plans[pid]
        low = len(a)+len(b)
        high = sum(max(1, k-1) for k in a+b)
        target = sorted(l for l in selected if low <= l <= high)
        if not target:
            continue
        ga, gb = groups(a), groups(b)
        K = c.kernels(bic, sum(a), sum(b))
        for total in target:
            for la in ga:
                lb = total-la
                if lb not in gb or (bic and la > lb):
                    continue
                for i in range(0, len(ga[la]), 160):
                    ai, _, alast, A = features(a, la, i, min(i+160, len(ga[la])))
                    G = [c.dot(x, k).T.copy() for x, k in zip(A, K)]
                    for j in range(i if bic and la == lb else 0, len(gb[lb]), 2048):
                        bj, bfirst, _, D = features(b, lb, j, min(j+2048, len(gb[lb])))
                        constrained = (la == lb) if bic else (a[-1] == b[0])
                        if constrained and bfirst.max() < alast.min():
                            continue
                        ok = bfirst[:, None] >= alast[None, :] if constrained else None
                        v0, v1 = (c.dot(x, g) for x, g in zip(D, G))
                        yield pid, total, ai, bj, ok, (v0 << 32) | v1

def tied_pairs(sorted_keys, full):
    n = 0
    wanted = []
    # Bucket boundaries use only the first residue, so neither kind of
    # tie is split. Count runs, not merely adjacent equalities.
    v = sorted_keys if full else sorted_keys >> 32
    hits = np.flatnonzero(v[1:] == v[:-1])
    if len(hits):
        starts = np.r_[0, np.flatnonzero(np.diff(hits) != 1)+1]
        lengths = np.diff(np.r_[starts, len(hits)])+1
        n = sum(comb(int(t), 2) for t in lengths)
        if full:
            wanted = v[hits[starts]].tolist()
    return n, wanted

observed = [Counter(), Counter()]
with TemporaryDirectory(prefix="leaf-census-", dir=lib.parent) as temp:
    paths = [Path(temp)/f"{i:02d}.bin" for i in range(64)]
    handles = []
    buffer = np.empty(1 << 19, dtype=np.uint64)
    used = 0

    def flush(n):
        if not n:
            return
        x = buffer[:n]
        bucket = (x >> 56).astype(np.uint8)
        ix = np.argsort(bucket, kind="stable")
        ends = np.cumsum(np.bincount(bucket, minlength=64))
        y = x[ix].astype("<u8", copy=False)
        prev = 0
        for h, end in zip(handles, ends):
            if end > prev:
                y[prev:end].tofile(h)
            prev = end

    try:
        for path in paths:
            handles.append(path.open("xb"))
        for pid, total, ai, bj, ok, x in blocks():
            v = x.ravel() if ok is None else x[ok]
            observed[int(pid == -1)][total] += len(v)
            pos = 0
            while pos < len(v):
                take = min(len(v)-pos, len(buffer)-used)
                buffer[used:used+take] = v[pos:pos+take]
                used += take
                pos += take
                if used == len(buffer):
                    flush(used)
                    used = 0
        flush(used)
    finally:
        for h in handles:
            h.close()
    for l in selected:
        assert (observed[0][l], observed[1][l]) == (U[l], B[l]), (l, observed)
    assert sum(path.stat().st_size for path in paths) == 8*expected

    digest = sha256()
    n1 = n2 = 0
    retained = []
    for path in paths:
        x = np.fromfile(path, dtype="<u8")
        x.sort()
        digest.update(memoryview(x).cast("B"))
        n1 += tied_pairs(x, False)[0]
        n, vals = tied_pairs(x, True)
        n2 += n
        retained.extend(vals)
        del x
    print("complete pooled leaf strata:", sorted(selected),
          "U:", sum(observed[0].values()), "B:", sum(observed[1].values()),
          "q=3 tied pairs:", n1, "two-point tied pairs:", n2,
          "sorted SHA256:", digest.hexdigest(), flush=True)

if retained:
    wanted = np.array(retained, dtype=c.U)
    trees = defaultdict(list)
    for pid, total, ai, bj, ok, x in blocks():
        hit = np.isin(x, wanted)
        if ok is not None:
            hit &= ok
        for j, i in zip(*np.nonzero(hit)):
            trees[int(x[j, i])].append(c.encoding(pid, int(ai[i]), int(bj[j])))
    assert sum(comb(len(v), 2) for v in trees.values()) == n2

    @lru_cache(None)
    def children(code):
        bits = bin(code)[3:-1]
        out = []
        depth = value = 0
        for bit in bits:
            value = 2*value+int(bit)
            depth += 1 if bit == "1" else -1
            if depth == 0:
                out.append(value)
                value = 0
        assert depth == 0
        return tuple(out)

    def coefficients(tree, w):
        # Kronecker packing: every weight-j coefficient is bounded by the
        # count of all weak compositions of j into 32 parts. No digit carries.
        bits = comb(w+31, 31).bit_length()+1
        mask = (1 << ((w+1)*bits))-1
        @lru_cache(None)
        def conditional(kids):
            row = [1 << (i*bits) for i in range(w+1)]
            for child in kids:
                s, f = conditional(children(child))
                row = [(v*(s-u)) & mask for v, u in zip(row, f)]
            return sum(row) & mask, row
        typ, enc = tree
        root = enc if typ == "U" else children(enc[0])+(enc[1],)
        val = conditional(root)[0]
        conditional.cache_clear()
        return [(val >> (bits*i)) & ((1 << bits)-1) for i in range(w+1)]

    for key, group in trees.items():
        for a, b in combinations(group, 2):
            assert a != b
            for w in (16, 32, 64, 128, 256, 496):
                x, y = coefficients(a, w), coefficients(b, w)
                first = next((i for i in range(w+1) if x[i] != y[i]), None)
                if first is not None:
                    print("separated", (key >> 32, key & 0xffffffff), a, b,
                          "first weight and counts:", first, x[first], y[first])
                    break
            else:
                for j in range(1, 33):
                    for i in range(496, j-1, -1):
                        x[i] -= x[i-j]
                print("COUNTEREXAMPLE:", a, b, "D32*S ascending coefficients:", x)
print("outside these leaf strata:", sum(all_l.values())-expected,
      "elapsed seconds:", round(monotonic()-start, 2))
```
