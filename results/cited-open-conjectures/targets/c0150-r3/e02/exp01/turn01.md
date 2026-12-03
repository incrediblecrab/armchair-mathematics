```python
from bisect import bisect_right
from itertools import combinations
from math import comb
import numpy as np

counts = [0, 1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766,
          12486, 32973, 87811, 235381, 634847]
off = [0] + np.cumsum(counts).tolist()
M, K = off[18], off[6]
size = np.repeat(np.arange(18, dtype=np.int8), counts)
base = np.full(M, -1, dtype=np.int32)
child = np.full(M, -1, dtype=np.int32)
segments = []

# A nonleaf is uniquely a smaller rooted host plus its largest root-child.
for n in range(2, 18):
    pos = off[n]
    for d in range(1, n):
        r = n - d
        cs = np.arange(off[d], off[d+1], dtype=np.int32)
        copies = np.searchsorted(child[off[r]:off[r+1]], cs, side="right")
        end = pos + int(copies.sum())
        child[pos:end] = np.repeat(cs, copies)
        base[pos:end] = (off[r] + np.arange(end-pos)
                         - np.repeat(np.cumsum(copies)-copies, copies))
        if end > pos:
            segments.append((pos, end, r, d))
        pos = end
    assert pos == off[n+1]
print("rooted hosts by order:", counts[1:], "pooled:", M, "branches:", K,
      "unordered host-pair/branch tests:", K*comb(M, 2), flush=True)

def grow(t, u, edges):
    while t:
        v = len(edges) + 1
        edges.append((u, v))
        grow(int(child[t]), v, edges)
        t = int(base[t])

def adjacency(edges):
    g = [[] for _ in range(len(edges)+1)]
    for u, v in edges:
        g[u].append(v)
        g[v].append(u)
    return g

def code(g, u, parent=-1):
    return "(" + "".join(sorted(code(g, v, u) for v in g[u] if v != parent)) + ")"

def rooted_code(t):
    e = []
    grow(t, 0, e)
    return code(adjacency(e), 0)

def attach(t, u, e):
    v = len(e)+1
    e.append((u, v))
    grow(t, v, e)
    return v

def edge_subset_value(e, geom, p):
    total = 0
    for mask in range(1 << len(e)):
        lab = list(range(len(e)+1))
        for i, (u, v) in enumerate(e):
            if mask >> i & 1:
                a, b = lab[u], lab[v]
                lab = [a if x == b else x for x in lab]
        w = (-1)**mask.bit_count()
        for a in set(lab):
            w = w * int(geom[lab.count(a)]) % p
        total += w
    return total % p

def evaluate(p, q0, ids):
    assert 17*(p-1)**2 < 2**63
    for q in range(q0, q0+200):
        if any(pow(q, k, p) == 1 for k in range(1, 40)):
            continue
        geom = np.array([0]+[pow(1-pow(q, k, p), -1, p)
                             for k in range(1, 40)], dtype=np.int64)
        F = np.zeros((M, 17), dtype=np.int32)  # columns are z^1,...,z^17
        S = np.empty(M, dtype=np.int64)
        F[0, 0], S[0] = 1, geom[1]
        for lo, hi, r, d in segments:
            for i in range(lo, hi, 4096):
                j = min(i+4096, hi)
                c = child[i:j]
                a = F[base[i:j], :r].astype(np.int64)
                b = F[c, :d].astype(np.int64)
                y = np.zeros((j-i, r+d), dtype=np.int64)
                y[:, :r] = a*S[c, None]
                for k in range(d):
                    y[:, k+1:k+1+r] -= a*b[:, k, None]
                y %= p
                F[i:j, :r+d] = y
                S[i:j] = (y @ geom[1:r+d+1]) % p
        zeros = int(np.count_nonzero(S == 0))
        print("field, q, zero host denominators:", p, q, zeros, flush=True)
        if not zeros:
            break
        del F, S  # Retry the whole pool, including comparisons across host sizes.
    else:
        raise ArithmeticError("No common regular evaluation found")

    # W[i-1,h] = L(z^i F_h); J(A,h)/S_A = S_h - L(F_A F_h)/S_A.
    indices = np.arange(1, 18)[:, None] + np.arange(1, 6)[None, :]
    W = (geom[indices] @ F[:K, :5].astype(np.int64).T) % p
    for a, h in [(0, 0), (2, 1), (3, 9), (8, 16), (16, 7)]:
        e = []
        grow(a, 0, e)
        assert edge_subset_value(e, geom, p) == S[a]
        attach(h, 0, e)
        equal = int(F[a].astype(np.int64) @ W[:, h]) % p
        assert edge_subset_value(e, geom, p) == (int(S[a])*int(S[h])-equal) % p

    ratios = np.empty((K, len(ids)), dtype=np.uint32)
    for i in range(0, len(ids), 8192):
        ix = ids[i:i+8192]
        s = S[ix]
        inv = np.ones_like(s)
        power, exponent = s.copy(), p-2
        while exponent:
            if exponent & 1:
                inv = inv*power % p
            power = power*power % p
            exponent //= 2
        assert np.all(inv*s % p == 1)
        equal = (F[ix].astype(np.int64) @ W) % p
        ratios[:, i:i+len(ix)] = ((S[:K] - equal*inv[:, None]) % p).T
    return ratios, q

R, q1 = evaluate(469762049, 3, np.arange(M, dtype=np.int32))
pairs = []
max_bucket = []
for row in R:
    order = np.argsort(row, kind="stable")
    values = row[order]
    hits = np.flatnonzero(values[1:] == values[:-1])
    tied, largest = [], 1
    if hits.size:
        for run in np.split(hits, np.flatnonzero(np.diff(hits) != 1)+1):
            bucket = order[run[0]:run[-1]+2].tolist()
            largest = max(largest, len(bucket))
            tied.extend(combinations(bucket, 2))
    pairs.append(np.array(tied, dtype=np.int32).reshape(-1, 2))
    max_bucket.append(largest)
sample = None
if len(pairs[0]):
    a, b = map(int, pairs[0][0])
    sample = a, b, int(R[0, a])
del R, row, order, values

active = np.unique(np.concatenate([ab.ravel() for ab in pairs]))
R2, q2 = evaluate(167772161, 7, active)
if sample:
    a, b, common = sample
    print("leaf example: rooted host codes, common first ratio, second ratios:",
          rooted_code(a), rooted_code(b), common,
          R2[0, np.searchsorted(active, [a, b])].tolist())

def numerator(e):
    # Evaluate D_n S at a power-of-two radix modulo radix^(degree+1).
    # Each signed coefficient is bounded by 2^n times the number of weak
    # n-part compositions of its weight, so centered digits recover it exactly.
    n = len(e)+1
    degree = comb(n, 2)
    bound = (1 << n)*comb(degree+n, n)
    bits = (2*bound).bit_length()
    radix, modulus = 1 << bits, 1 << (bits*(degree+1))
    geom = [0]+[pow(1-(1 << (bits*k)), -1, modulus) for k in range(1, n+1)]
    g = adjacency(e)
    def visit(u, parent):
        a = [0, 1]
        for v in g[u]:
            if v == parent:
                continue
            b, sv = visit(v, u)
            factor = [sv]+[-x for x in b[1:]]
            c = [0]*(len(a)+len(b)-1)
            for i in range(1, len(a)):
                for j, x in enumerate(factor):
                    c[i+j] += a[i]*x
            a = [x % modulus for x in c]
        return a, sum(x*geom[k] for k, x in enumerate(a)) % modulus
    val = visit(0, -1)[1]
    for k in range(1, n+1):
        val = (val*(1-(1 << (bits*k)))) % modulus
    out = []
    for _ in range(degree+1):
        c = val % radix
        if c > radix//2:
            c -= radix
        assert abs(c) <= bound
        out.append(c)
        val = (val-c)//radix
    return out

first = second = iso = noniso = certified = cross = 0
for h, ab in enumerate(pairs):
    ix = np.searchsorted(active, ab)
    remaining = ab[R2[h, ix[:, 0]] == R2[h, ix[:, 1]]]
    first += len(ab)
    second += len(remaining)
    cross += int(np.count_nonzero(size[ab[:, 0]] != size[ab[:, 1]]))
    print("H, first tied pairs, largest bucket, second tied pairs:",
          rooted_code(h), len(ab), max_bucket[h], len(remaining), flush=True)
    for a, b in remaining.tolist():
        e = []
        grow(a, 0, e)
        root_b = attach(b, 0, e)
        ea, eb = e.copy(), e.copy()
        attach(h, 0, ea)
        attach(h, root_b, eb)
        ga, gb = adjacency(ea), adjacency(eb)
        if min(code(ga, v) for v in range(len(ga))) == min(code(gb, v) for v in range(len(gb))):
            iso += 1
            continue
        noniso += 1
        na, nb = numerator(ea), numerator(eb)
        if na == nb:
            certified += 1
            print("CERTIFIED: edge lists and common ascending numerator:", ea, eb, na, flush=True)
        else:
            k = next(i for i in range(len(na)) if na[i] != nb[i])
            print("exact split at numerator degree:", k, na[k], nb[k], flush=True)
print("totals: first ties, cross-order first ties, second ties, isomorphic,"
      " nonisomorphic, certified:", first, cross, second, iso, noniso, certified)
```
