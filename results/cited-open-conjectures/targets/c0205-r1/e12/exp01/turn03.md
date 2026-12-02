```python
import hashlib, json, math
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, groupby, permutations, product

import networkx as nx
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

# Self-contained: regenerate and verify the first turn's manifest in memory.
ALL = (1 << 11) - 1
def line(x):
    return (json.dumps(x, separators=(",", ":")) + "\n").encode()

@lru_cache(None)
def bits(m):
    return tuple(i for i in range(m.bit_length()) if m >> i & 1)

def transpose(rows, n):
    return tuple(sum(1 << i for i, r in enumerate(rows) if r >> j & 1) for j in range(n))

trees = defaultdict(dict)
for n in range(1, 13):
    for g in ([nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)):
        color = nx.bipartite.color(g)
        for flip in range(2):
            def enc(v, parent):
                return (color[v] ^ flip, tuple(sorted(enc(w, v) for w in g[v] if w != parent)))
            roots = [enc(v, None) for v in g]
            key = min(roots)
            if key in trees[n]:
                continue
            def stab(k):
                ch = k[1]
                return math.prod(stab(c) for c in ch) * math.prod(
                    math.factorial(v) for v in Counter(ch).values())
            ny = sum((v ^ flip) == 0 for v in color.values())
            charge = n == 1 or n - 1 + sum(d == 1 for _, d in g.degree()) <= 10
            trees[n][key] = ny, roots.count(key) * stab(key), charge

def partitions(rem, k, low=1):
    if k == 1:
        if rem >= low:
            yield (rem,)
        return
    for a in range(low, rem // k + 1):
        for p in partitions(rem-a, k-1, a):
            yield (a,) + p

@lru_cache(None)
def labelled(y, x, c):
    if not c:
        return int(y == x == 0)
    if y+x < c:
        return 0
    ans = 0
    for a in range(y+1):
        for b in range(x+1):
            if a+b == 0 or (y and not a) or (not y and not b):
                continue
            nt = 1 if a+b == 1 else (a**(b-1) * b**(a-1) if a*b else 0)
            ways = math.comb(y-1, a-1)*math.comb(x, b) if y else math.comb(x-1, b-1)
            ans += ways * nt * labelled(y-a, x-b, c-1)
    return ans

flowstats = Counter()

# Side 0 = Y interior. Side 1 = transposed X interior.
# Column bounds [2,3] plus total 3n-3 choose exactly three matched vertices.
# On side 1, degree sum 29 chooses exactly one exceptional vertex.
@lru_cache(120000)
def completion(side, deg, allowed):
    n = len(deg)
    F = 3*n-3
    lo = tuple(max(0, 4-d) for d in deg)
    hi = tuple(min(4+side-d, m.bit_count()) for d, m in zip(deg, allowed))
    cols = transpose(allowed, n)
    if (any(h < l for h, l in zip(hi, lo)) or not sum(lo) <= F <= sum(hi)
            or any(c.bit_count() < 2 for c in cols)
            or sum(min(3, c.bit_count()) for c in cols) < F):
        flowstats["local_reject"] += 1
        return None
    s, t, ss, tt = range(2*n, 2*n+4)
    cap = np.zeros((tt+1, tt+1), dtype=np.int32)
    bal = [0]*(tt+1)
    def edge(u, v, low, high):
        cap[u, v] = high-low
        bal[u] -= low
        bal[v] += low
    for i, m in enumerate(allowed):
        edge(s, i, lo[i], hi[i])
        for j in bits(m):
            edge(i, n+j, 0, 1)
    for j in range(n):
        edge(n+j, t, 2, 3)
    edge(t, s, F, F)
    need = sum(max(v, 0) for v in bal)
    for i, v in enumerate(bal):
        if v > 0:
            cap[ss, i] = v
        elif v < 0:
            cap[i, tt] = -v
    f = maximum_flow(csr_matrix(cap), ss, tt)
    mat = f.flow.toarray()
    if int(f.flow_value) != need:
        residual = cap-mat
        reach = [ss]
        seen = {ss}
        for u in reach:
            for v in map(int, np.flatnonzero(residual[u] > 0)):
                if v not in seen:
                    seen.add(v)
                    reach.append(v)
        other = sorted(set(range(tt+1))-seen)
        cut = int(cap[np.ix_(reach, other)].sum())
        assert tt not in seen and cut == int(f.flow_value) < need
        flowstats["verified_cut_reject"] += 1
        return None
    rows = tuple(sum(1 << j for j in range(n) if mat[i, n+j] == 1) for i in range(n))
    assert all(not (m & ~a) and not (m >> i & 1)
               for i, (m, a) in enumerate(zip(rows, allowed)))
    assert sorted(c.bit_count() for c in transpose(rows, n)) == [2]*3 + [3]*(n-3)
    assert sorted(m.bit_count()+d for m, d in zip(rows, deg)) == (
        [4]*n if not side else [4]*(n-1)+[5])
    flowstats["verified_completion"] += 1
    return rows

@lru_cache(None)
def single(side, inside, outside, b):
    u = len(inside)
    n = u+len(outside)
    b = min(b, len(outside))
    if any(4-d > u+b-1 for d in inside) or (n > u+b and n-u-1 < 2):
        return False
    seen = set()
    for inds in combinations(range(len(outside)), b):
        bv = tuple(outside[i] for i in inds)
        if bv in seen:
            continue
        seen.add(bv)
        rest = tuple(outside[i] for i in range(len(outside)) if i not in inds)
        allowed = tuple(((1 << (u+b if i < u else n))-1) & ~(1 << i) for i in range(n))
        if completion(side, inside+bv+rest, allowed) is not None:
            return True
    return False

def options(rows, edgeids):
    n = len(rows)
    full = (1 << n)-1
    hits = [0]*(full+1)
    twice = hits.copy()
    for u in range(1, full+1):
        bit = u & -u
        i = bit.bit_length()-1
        v = u ^ bit
        hits[u] = hits[v] | rows[i]
        twice[u] = twice[v] | (hits[v] & rows[i])
        unique = hits[u] & ~twice[u]
        b = 3-hits[u].bit_count()
        if b >= 0 and unique:
            mark = sum(1 << edgeids[i, j] for i in bits(u) for j in bits(rows[i] & unique))
            yield u, b, mark

def support(side, rows, ids):
    full = (1 << len(rows))-1
    deg = [r.bit_count() for r in rows]
    result = 0
    for u, b, mark in options(rows, ids):
        if mark & ~result and single(side, tuple(sorted(deg[i] for i in bits(u))),
                                    tuple(sorted(deg[i] for i in bits(full ^ u))), b):
            result |= mark
    return result

def sides_of(rows):
    ids = {(i, j): e for e, (i, j) in enumerate(
        (i, j) for i, m in enumerate(rows) for j in bits(m))}
    return ((rows, ids), (transpose(rows, 7), {(j, i): e for (i, j), e in ids.items()}))

manifest = hashlib.sha256()
counts = Counter()
weights = Counter()
survivors = []
fact = math.factorial(8)*math.factorial(7)
for p in partitions(15, 4):
    pools = [combinations_with_replacement(sorted(trees[n]), len(list(grp)))
             for n, grp in groupby(p)]
    for groups in product(*pools):
        keys = sum(groups, ())
        info = [trees[n][k] for n, k in zip(p, keys)]
        if sum(v[0] for v in info) != 8:
            continue
        aut = math.prod(v[1] for v in info)*math.prod(math.factorial(m) for m in Counter(keys).values())
        wt, rem = divmod(fact, aut)
        assert not rem
        charge = int(all(v[2] for v in info))
        idx = [0, 0]
        rows = [0]*8
        def number(k):
            c, ch = k
            i = idx[c]
            idx[c] += 1
            for w in ch:
                j = number(w)
                if c == 0:
                    rows[i] |= 1 << j
                else:
                    rows[j] |= 1 << i
            return i
        for k in keys:
            number(k)
        assert idx == [8, 7] and sum(m.bit_count() for m in rows) == 11
        rows = tuple(rows)
        sides = sides_of(rows)
        dx = [m.bit_count() for m in sides[1][0]]
        degree = max(m.bit_count() for m in rows) <= 4 and max(dx) <= 5 and dx.count(5) <= 1
        my, mx = (support(s, r, ids) for s, (r, ids) in enumerate(sides)) if degree else (-1, -1)
        good = degree and (my | mx) == ALL
        for tag, passed in (("all", True), ("degree", degree), ("charge", charge),
                            ("degree_charge", degree and charge), ("unary", good),
                            ("unary_charge", good and charge)):
            if passed:
                counts[tag] += 1
                weights[tag] += wt
        manifest.update(line([p, rows, wt, charge, my, mx]))
        if good:
            survivors.append((rows, charge, wt, my, mx))

assert weights["all"] == labelled(8, 7, 4) == 73006381056
assert manifest.hexdigest() == "23e282c6e5718954a5dc5a46208ac666383aa240ad3b1ab57327f0062861d52a"
print("verified forest manifest", manifest.hexdigest(), dict(counts), dict(weights), flush=True)

def patterns(side, rows, ids):
    n = len(rows)
    full = (1 << n)-1
    base = tuple(full ^ (1 << i) for i in range(n))
    deg = tuple(m.bit_count() for m in rows)
    pats = {}
    for u, b, mark in options(rows, ids):
        ext = bits(full ^ u)
        for B in combinations(ext, min(b, len(ext))):
            dest = u | sum(1 << j for j in B)
            a = tuple(m & dest if u >> i & 1 else m for i, m in enumerate(base))
            if a in pats or completion(side, deg, a) is not None:
                pats[a] = pats.get(a, 0) | mark
    union = 0
    for m in pats.values():
        union |= m
    return base, deg, pats, union

def join(rec):
    rows, charge, wt, my, mx = rec
    sides = [patterns(s, r, ids) for s, (r, ids) in enumerate(sides_of(rows))]
    assert [s[3] for s in sides] == [my, mx]
    opts = [[] for _ in range(11)]
    for s, (_, deg, pats, _) in enumerate(sides):
        for a, mark in pats.items():
            for e in bits(mark):
                opts[e].append((s, a, mark))
    stats = Counter()
    audit = hashlib.sha256()
    @lru_cache(None)
    def dfs(ay, ax, covered):
        state = (ay, ax)
        stats["nodes"] += 1
        if covered == ALL:
            stats["cover"] += 1
            return tuple(completion(s, sides[s][1], state[s]) for s in range(2))
        best = None
        pivot = None
        for e in sorted(bits(ALL ^ covered), key=lambda e: (len(opts[e]), e)):
            valid = {}
            for s, p, mark in opts[e]:
                a = tuple(m & v for m, v in zip(state[s], p))
                if completion(s, sides[s][1], a) is not None:
                    valid[s, a] = valid.get((s, a), 0) | mark
            if not valid:
                stats["empty_pivot"] += 1
                audit.update(line(["dead", ay, ax, covered, e]))
                return None
            if best is None or len(valid) < len(best):
                pivot, best = e, valid
        stats["branches"] += len(best)
        audit.update(line(["split", ay, ax, covered, pivot, len(best)]))
        for (s, a), mark in sorted(best.items(), key=lambda z: (-(z[1] & ~covered).bit_count(), z[0])):
            ans = dfs(ay if s else a, a if s else ax, covered | mark)
            if ans is not None:
                return ans
        return None
    ans = dfs(sides[0][0], sides[1][0], 0)
    return [rows, charge, wt, [len(s[2]) for s in sides], dict(stats), audit.hexdigest(), ans]

out = [join(r) for r in survivors]
joint = [r for r in out if r[-1] is not None]
print("joint-cover orbit counts (component-charge-pass, has joint cover)",
      sorted(Counter((r[1], r[-1] is not None) for r in out).items()))
print("DFS", dict(sum((Counter(r[4]) for r in out), Counter())))
print("flow certificates", dict(flowstats), "cache", completion.cache_info())
print("joint manifest SHA256", hashlib.sha256(b"".join(map(line, out))).hexdigest(), flush=True)

# If a joint cover exists, try its first interior completion with every pairing.
# A negative result here alone is not an exclusion of other completions.
V = (1 << 15)-1
deletions = [sum(1 << i for i in S) for d in range(3) for S in combinations(range(15), d)]
assert len(deletions) == 121
def reach(rows, source, live):
    seen = front = 1 << source
    while front:
        nxt = 0
        for i in bits(front):
            nxt |= rows[i]
        front = nxt & live & ~seen
        seen |= front
    return seen

for r in joint:
    heavy, charge, wt = r[:3]
    yi, xt = r[-1]
    xi = transpose(xt, 7)
    xm = [i for i, m in enumerate(xi) if m.bit_count() == 2]
    ym = [i for i, m in enumerate(transpose(yi, 8)) if m.bit_count() == 2]
    assert len(xm) == len(ym) == 3
    tests = []
    for perm in permutations(ym):
        D = list(xi) + [(m << 7) | h for m, h in zip(yi, heavy)]
        for x, y in zip(xm, perm):
            D[x] |= 1 << (7+y)
        T = transpose(D, 15)
        fail = []
        for S in deletions:
            live = V ^ S
            v = bits(live)[0]
            if reach(D, v, live) != live or reach(T, v, live) != live:
                fail.append(S)
        tests.append(len(fail))
        if not fail:
            cert = []
            for i, h in enumerate(heavy):
                for x in bits(h):
                    y = i+7
                    H = D.copy()
                    H[y] ^= 1 << x
                    sep = next(S for S in deletions if not S & ((1 << x) | (1 << y))
                               and not reach(H, y, V ^ S) & (1 << x))
                    cert.append((y, x, bits(sep)))
            assert len(cert) == 11
            assert all(D[x].bit_count() == 3 and T[x].bit_count() >= 4 for x in range(7))
            assert all(D[y].bit_count() == 4 and T[y].bit_count() == 3 for y in range(7, 15))
            print("COUNTEREXAMPLE X=0..6,Y=7..14", D, "all 121 passed; heavy separators", cert)
    print("joint survivor", heavy, "charge", charge, "interiors", r[-1],
          "first-completion failed deletion counts in six pairing orders", tests)
```
