```python
from collections import Counter, defaultdict
from functools import cache, lru_cache
from hashlib import sha256
from itertools import combinations
from math import comb, prod
from pathlib import Path
from shutil import disk_usage
from tempfile import TemporaryDirectory
from time import monotonic
import numpy as np

start = monotonic()
P = 998244353
u64 = np.uint64
W = [[0] + [pow((1-pow(q, j, P)) % P, -1, P) for j in range(1, 33)]
     for q in (3, 9)]
den = tuple(prod(1-pow(q, j, P) for j in range(1, 33)) % P for q in (3, 9))
assert den == (351839196, 497497185)

# Everything is regenerated in this run; no prior workspace is needed.
forest = [1] + [0]*31
R = [0]
for k in range(1, 17):
    R.append(forest[k-1])
    if k < 16:
        forest = [sum(comb(R[k]+j-1, j)*forest[t-j*k]
                      for j in range(t//k+1)) for t in range(32)]

code = [None, np.array([2], dtype=u64)]
last = [None, np.zeros(1, dtype=np.int8)]
idx = [None, np.zeros(1, dtype=np.int32)]
# 32*(number of childless vertices) + (number of fringe subtrees of order 2).
sig = [None, np.array([32], dtype=np.int16)]
F = [[None, np.ones((1, 1), dtype=np.uint32)] for w in W]
S = [[None, np.array([w[1]], dtype=np.uint32)] for w in W]
for n in range(2, 17):
    code.append(np.empty(R[n], dtype=u64))
    last.append(np.empty(R[n], dtype=np.int8))
    idx.append(np.empty(R[n], dtype=np.int32))
    sig.append(np.empty(R[n], dtype=np.int16))
    for f in F:
        f.append(np.empty((R[n], n), dtype=np.uint32))
    pos = 0
    for k in range(1, n):
        t = n-k
        elig = np.flatnonzero(last[t] <= k)
        lo = np.where(last[t][elig] == k, idx[t][elig], 0)
        mult = R[k]-lo.astype(np.int64)
        m = int(mult.sum())
        if not m:
            continue
        tt = np.repeat(elig, mult)
        cc = np.arange(m)-np.repeat(np.cumsum(mult)-mult-lo, mult)
        for off in range(0, m, 4096):
            i, j = tt[off:off+4096], cc[off:off+4096]
            sl = slice(pos, pos+len(i))
            code[n][sl] = (((code[t][i] >> 1) << (2*k)) | code[k][j]) << 1
            last[n][sl], idx[n][sl] = k, j
            sig[n][sl] = sig[t][i]+sig[k][j]-32*(t == 1)-(t == 2)+(n == 2)
            for f, s in zip(F, S):
                a = f[t][i].astype(u64)
                h = np.column_stack((s[k][j], P-f[k][j])).astype(u64)
                y = np.zeros((len(i), n), dtype=u64)
                for d in range(t):
                    y[:, d:d+k+1] += a[:, d, None]*h
                f[n][sl] = y % P
            pos += len(i)
    assert pos == R[n] == len(np.unique(code[n]))
    for f, s, w in zip(F, S, W):
        s.append((f[n].astype(u64) @ np.asarray(w[1:n+1], dtype=u64)
                  % P).astype(np.uint32))
del a, h, y, tt, cc
leaves = [None] + [s//32 for s in sig[1:]]

# Independently count the global strata. At a primitive 31st root zeta,
# (1-q^31) S_T evaluated at zeta equals L/(1-zeta): a component of
# size 31 requires deleting precisely one leaf edge. Thus these leaf
# strata cannot collide with any omitted stratum.
freq = [None] + [dict(zip(map(int, a), map(int, b))) for a, b in
                  (np.unique(s, return_counts=True) for s in sig[1:])]
der = [Counter() for _ in range(32)]
for k in range(1, 16):
    for v, m in freq[k].items():
        for j in range(1, 31//k+1):
            der[k*j][v*j] += k*m
H = [Counter({0: 1})]
for n in range(1, 32):
    z = Counter()
    for d in range(1, n+1):
        for v, a in der[d].items():
            for e, b in H[n-d].items():
                z[v+e] += a*b
    assert all(x % n == 0 for x in z.values())
    H.append(Counter({v: x//n for v, x in z.items()}))
U2, B2 = H[31], Counter()
for v, a in freq[16].items():
    B2[2*v] += comb(a+1, 2)
    for e, b in freq[16].items():
        if e > v:
            B2[v+e] += a*b
def by_leaf(c):
    out = Counter()
    for v, n in c.items():
        out[v//32] += n
    return out
U, B = by_leaf(U2), by_leaf(B2)
population = U+B
assert (sum(U.values()), sum(B.values())) == (82270184950, 27702225271)
print("D32 residues:", den, "rooted halves:", R[16], flush=True)
print("leaf count: (U, B, largest joint leaf/twig stratum)",
      {l: (U[l], B[l], max(m for v, m in (U2+B2).items() if v//32 == l))
       for l in sorted(population)}, flush=True)

@cache
def count(part):
    return prod(comb(R[k]+m-1, m) for k, m in Counter(part).items())

def partitions(n, least=1):
    if n == 0:
        yield ()
    for k in range(least, min(n, 15)+1):
        for tail in partitions(n-k, k):
            yield (k,)+tail

# Move all singleton limbs into the common kernel before splitting.
plans = []
for pr in partitions(31):
    m = pr.count(1)
    r = pr[m:]
    a, b = min(((r[:i], r[i:]) for i in range(len(r)+1)),
               key=lambda ab: (max(map(count, ab)), count(ab[0])*count(ab[1]),
                               abs(sum(ab[0])-sum(ab[1]))))
    plans.append((m, a, b))
assert len(plans) == 6158

@cache
def ctable(k, j):
    return np.array([comb(i, j) for i in range(R[k]+j-1)], dtype=np.int64)

def decode(part, ranks):
    rank = np.array(ranks, dtype=np.int64, copy=True)
    ids = []
    for k, m in Counter(part).items():
        base = comb(R[k]+m-1, m)
        r = rank % base
        rank //= base
        if m == 1:
            ids.append(r)
        else:
            group = []
            for j in range(m, 0, -1):
                tab = ctable(k, j)
                v = np.searchsorted(tab, r, side="right")-1
                group.append(v-j+1)
                r = r-tab[v]
            ids.extend(reversed(group))
    assert not np.any(rank)
    return ids

@lru_cache(maxsize=40)
def groups(part):
    if len(part) == 1:
        ls = leaves[part[0]]
    else:
        n = count(part)
        ls = np.zeros(n, dtype=np.int16)
        for i in range(0, n, 8192):
            r = np.arange(i, min(i+8192, n), dtype=np.int64)
            for k, j in zip(part, decode(part, r)):
                ls[i:i+len(r)] += leaves[k][j]
    return {int(l): np.flatnonzero(ls == l).astype(np.int32) for l in np.unique(ls)}

@lru_cache(maxsize=24)
def features(part, l, lo, hi):
    ranks = groups(part)[l][lo:hi]
    if part == (16,):
        return ranks, ranks, ranks, tuple(f[16][ranks].astype(u64) for f in F)
    ids = decode(part, ranks)
    polys = []
    for f, s in zip(F, S):
        x = np.ones((len(ranks), 1), dtype=u64)
        for k, j in zip(part, ids):
            h = np.column_stack((s[k][j], P-f[k][j])).astype(u64)
            y = np.zeros((len(ranks), x.shape[1]+k), dtype=u64)
            for d in range(k+1):
                y[:, d:d+x.shape[1]] += h[:, d, None]*x
            x = y % P
        polys.append(x)
    return ranks, ids[0] if ids else ranks, ids[-1] if ids else ranks, tuple(polys)

@cache
def kernels(bic, m, a, b):
    out = []
    for w in W:
        if bic:
            out.append(np.array([[(w[i]*w[j]-w[i+j]) % P for j in range(1, 17)]
                                 for i in range(1, 17)], dtype=u64))
        else:
            v = [sum((-1)**j*comb(m, j)*pow(w[1], m-j, P)*w[1+d+j]
                     for j in range(m+1)) % P for d in range(a+b+1)]
            out.append(np.array([v[i:i+b+1] for i in range(a+1)], dtype=u64))
    return out

def dot(x, y):
    if x.shape[1] <= 16:
        return (x @ y) % P
    z = (x[:, :16] @ y[:16]) % P
    for i in range(16, x.shape[1], 16):
        z += (x[:, i:i+16] @ y[i:i+16]) % P
    return z % P

cap = min(240_000_000, disk_usage(".").free//(32*8))
selected = []
expected = 0
for l in sorted(population, key=lambda l: (population[l], l)):
    if expected+population[l] <= cap:
        selected.append(l)
        expected += population[l]
print("complete leaf strata selected:", sorted(selected), "trees:", expected,
      "temporary bytes:", 8*expected, flush=True)

def blocks():
    for pid in range(-1, len(plans)):
        bic = pid == -1
        m, a, b = (0, (16,), (16,)) if bic else plans[pid]
        low, high = m+len(a)+len(b), m+sum(k-1 for k in a+b)
        target = [l for l in selected if low <= l <= high]
        if not target:
            continue
        ga, gb = groups(a), groups(b)
        K = kernels(bic, m, sum(a), sum(b))
        for total in target:
            for la, ais in ga.items():
                lb = total-m-la
                if lb not in gb or (bic and la > lb):
                    continue
                bjs = gb[lb]
                for i in range(0, len(ais), 256):
                    ai, _, alast, A = features(a, la, i, min(i+256, len(ais)))
                    G = [dot(x, k).T.copy() for x, k in zip(A, K)]
                    for j in range(i if bic and la == lb else 0, len(bjs), 2048):
                        bj, bfirst, _, D = features(b, lb, j, min(j+2048, len(bjs)))
                        constrained = (la == lb) if bic else bool(a and b and a[-1] == b[0])
                        if constrained and bfirst.max() < alast.min():
                            continue
                        ok = bfirst[:, None] >= alast[None, :] if constrained else None
                        v0, v1 = (dot(x, g) for x, g in zip(D, G))
                        yield pid, total, ai, bj, ok, (v0 << 32) | v1

def ties(x, both):
    y = x if both else x >> 32
    hit = np.flatnonzero(y[1:] == y[:-1])
    if not len(hit):
        return 0, []
    starts = np.r_[0, np.flatnonzero(np.diff(hit) != 1)+1]
    lengths = np.diff(np.r_[starts, len(hit)])+1
    return int(np.sum(lengths*(lengths-1)//2)), y[hit[starts]].tolist() if both else []

obs = [Counter(), Counter()]
with TemporaryDirectory(prefix="ps32-leaves-", dir=".") as tmp:
    paths = [Path(tmp)/f"{n}.bin" for n in range(64)]
    handles = []
    buffer = np.empty(1 << 19, dtype=u64)
    def flush(n):
        if not n:
            return
        x = buffer[:n]
        bucket = (x >> 56).astype(np.uint8)
        ends = np.cumsum(np.bincount(bucket, minlength=64))
        y = x[np.argsort(bucket, kind="stable")].astype("<u8", copy=False)
        prev = 0
        for h, end in zip(handles, ends):
            if end > prev:
                y[prev:end].tofile(h)
            prev = end
    try:
        for path in paths:
            handles.append(path.open("xb"))
        used = 0
        for pid, total, ai, bj, ok, x in blocks():
            v = x.ravel() if ok is None else x[ok]
            obs[int(pid == -1)][total] += len(v)
            pos = 0
            while pos < len(v):
                take = min(len(v)-pos, len(buffer)-used)
                buffer[used:used+take] = v[pos:pos+take]
                pos += take
                used += take
                if used == len(buffer):
                    flush(used)
                    used = 0
        flush(used)
    finally:
        for h in handles:
            h.close()
    assert all((obs[0][l], obs[1][l]) == (U[l], B[l]) for l in selected)
    assert sum(path.stat().st_size for path in paths) == 8*expected
    digest = sha256()
    n1 = n2 = 0
    retained = []
    for path in paths:
        x = np.fromfile(path, dtype="<u8")
        x.sort()
        digest.update(memoryview(x).cast("B"))
        n1 += ties(x, False)[0]
        n, vals = ties(x, True)
        n2 += n
        retained.extend(vals)
    print("verified enumeration U, B:", sum(obs[0].values()), sum(obs[1].values()),
          "q=3 tied unordered pairs:", n1, "two-point tied unordered pairs:", n2,
          "SHA256 of sorted packed residues:", digest.hexdigest(), flush=True)

def encoding(pid, i, j):
    if pid == -1:
        return "B", tuple(sorted((int(code[16][i]), int(code[16][j]))))
    m, a, b = plans[pid]
    ids = decode(a, [i])+decode(b, [j])
    return "U", (2,)*m+tuple(int(code[k][v[0]]) for k, v in zip(a+b, ids))

@cache
def children(word):
    depth = v = 0
    out = []
    for bit in bin(word)[3:-1]:
        v = 2*v+int(bit)
        depth += 1 if bit == "1" else -1
        if depth == 0:
            out.append(v)
            v = 0
    assert depth == 0
    return tuple(out)

def coefficients(tree, w):
    bits = comb(w+31, 31).bit_length()+1
    mask = (1 << ((w+1)*bits))-1
    @cache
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
    return [(val >> (i*bits)) & ((1 << bits)-1) for i in range(w+1)]

if retained:
    wanted = np.array(retained, dtype=u64)
    trees = defaultdict(list)
    for pid, l, ai, bj, ok, x in blocks():
        hit = np.isin(x, wanted)
        if ok is not None:
            hit &= ok
        for j, i in zip(*np.nonzero(hit)):
            trees[int(x[j, i])].append(encoding(pid, int(ai[i]), int(bj[j])))
    assert sum(comb(len(v), 2) for v in trees.values()) == n2
    for key, group in trees.items():
        for a, b in combinations(group, 2):
            assert a != b
            for w in (16, 32, 64, 128, 256, 496):
                x, y = coefficients(a, w), coefficients(b, w)
                d = next((i for i in range(w+1) if x[i] != y[i]), None)
                if d is not None:
                    print("separated", (key >> 32, key & 0xffffffff), a, b,
                          "first weight, counts:", d, x[d], y[d], flush=True)
                    break
            else:
                for j in range(1, 33):
                    for i in range(496, j-1, -1):
                        x[i] -= x[i-j]
                print("COUNTEREXAMPLE:", a, b, "D32*S ascending coefficients:", x, flush=True)
print("trees outside these complete strata:", sum(population.values())-expected,
      "elapsed seconds:", round(monotonic()-start, 2))
```
