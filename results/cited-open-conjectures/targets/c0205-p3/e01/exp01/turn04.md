```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

start = monotonic()
V = tuple(range(8))
E = tuple((u, v) for u in V for v in V if u != v)
idx = {e: i for i, e in enumerate(E)}
ALL = (1 << 56) - 1
rows = [sum(1 << i for i, (u, v) in enumerate(E) if u == x) for x in V]
cols = [sum(1 << i for i, (u, v) in enumerate(E) if v == x) for x in V]
M = rows + cols

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def setup(q):
    I = {0, 1, 2}
    O = set(range(q)) | set(range(3, 6-q))
    G = tuple(tuple(sorted(g)) for g in (I-O, O-I, I&O, set(V)-(I|O)))
    seam = [int(x in O) for x in V] + [int(x in I) for x in V]
    cuts = set()
    for b in range(1, 256):
        U = set(bits(b))
        B = set(V) - U
        for P, rev in ((O, False), (I, True)):
            t = len(P & U)
            if t < 3:
                for S in combinations(sorted(B), 2-t):
                    cuts.add(sum(1 << idx[(v, u) if rev else (u, v)]
                                 for u in U for v in B.difference(S)))
    C = []
    for c in sorted(cuts, key=lambda x: (x.bit_count(), x)):
        if not any(d & c == d for d in C):
            C.append(c)
    return G, seam, C

def profiles(G, joints):
    flip = (0, 2, 1, 3)
    for p in product(*(combinations_with_replacement(range(4), len(g)) for g in G)):
        if sum(s.count(0) for s in p) != joints:
            continue
        rev = tuple(tuple(sorted(flip[x] for x in s)) for s in (p[1], p[0], p[2], p[3]))
        if p <= rev:
            yield p

def solve(data, profile, budget):
    G, seam, C = data
    role = [None] * 8
    for g, p in zip(G, profile):
        for x, s in zip(g, p):
            role[x] = s
    high = [bool(s & 2) for s in role] + [bool(s & 1) for s in role]
    lo = [3 + int(h) - d for h, d in zip(high, seam)]
    hi = [7 if h else 3-d for h, d in zip(high, seam)]
    heavy = sum(1 << i for i, (u, v) in enumerate(E) if high[u] and high[8+v])
    allowed, forced = ALL, 0
    while True:
        before = (allowed, forced, tuple(lo), tuple(hi))
        for j, mask in enumerate(M):
            lo[j] = max(lo[j], (forced & mask).bit_count())
            hi[j] = min(hi[j], (allowed & mask).bit_count())
        if any(l > h for l, h in zip(lo, hi)):
            return "degree", None
        # Both sets of eight internal degrees must sum to the same arc count.
        L = max(sum(lo[:8]), sum(lo[8:]))
        H = min(sum(hi[:8]), sum(hi[8:]))
        if L > H:
            return "balance", None
        for base in (0, 8):
            sl, sh = sum(lo[base:base+8]), sum(hi[base:base+8])
            for j in range(base, base+8):
                l, h = lo[j], hi[j]
                lo[j], hi[j] = max(l, L-sh+h), min(h, H-sl+l)
                mask = M[j]
                if lo[j] > hi[j]:
                    return "balance", None
                if lo[j] == (allowed & mask).bit_count():
                    forced |= allowed & mask
                if hi[j] == (forced & mask).bit_count():
                    allowed &= ~mask | forced
        if forced & ~allowed:
            return "degree", None
        support, poss = 0, {}
        for c in C:
            if not c & allowed:
                return "cut", None
            z = heavy & allowed & c
            f = forced & c
            if f:
                z &= f if not f & (f-1) else 0
            if z:
                outside = allowed & ~c
                for m, l in zip(M, lo):
                    deficit = l - (outside & m).bit_count()
                    if deficit > 0:
                        z = z & m if deficit == 1 else 0
                        if not z:
                            break
            if z:
                poss[c] = z
                support |= z
        allowed &= ~(heavy & ~support)
        if forced & ~allowed:
            return "private", None
        if before == (allowed, forced, tuple(lo), tuple(hi)):
            break

    F = [[i+1] for i in bits(forced)] + [[-i-1] for i in bits(ALL ^ allowed)]
    F.extend([i+1 for i in bits(c & allowed)] for c in C if not c & forced)
    for mask, l, h in zip(M, lo, hi):
        free = list(bits(mask & allowed & ~forced))
        n = (mask & forced).bit_count()
        if l > n:
            F.extend([i+1 for i in s] for s in combinations(free, len(free)-(l-n)+1))
        if h-n < len(free):
            F.extend([-i-1 for i in s] for s in combinations(free, h-n+1))

    w = 56
    private = [[] for _ in E]
    for c, z in poss.items():
        for i in bits(z):
            w += 1
            private[i].append(w)
            F.extend([-w, -j-1] for j in bits(c & allowed & ~(1 << i)))
    for i in bits(heavy & allowed):
        F.append([-i-1, *private[i]])
    with Solver(name="m22", bootstrap_with=F) as solver:
        solver.conf_budget(budget)
        res = solver.solve_limited()
        if res is None:
            return "deferred", None
        if not res:
            return "unsat", None
        mod = set(solver.get_model())
        g = sum(1 << i for i in range(56) if i+1 in mod)
    assert all(c & g for c in C)
    assert all(any(c & g == 1 << i for c in C) for i in bits(g))
    deg = [(g & m).bit_count()+d for m, d in zip(M, seam)]
    assert [int(deg[x] > 3)*2 + int(deg[8+x] > 3) for x in V] == role
    return "sat", ([sum(1 << v for v in V if u != v and g >> idx[u,v] & 1)
                    for u in V], list(zip(deg[8:], deg[:8])))

data = [setup(q) for q in range(4)]
jobs = [(q, t) for t in (0, 1) for q in range(4)] + [(q, 2) for q in (2, 3)]
for q, t in jobs:
    cases = list(profiles(data[q][0], t))
    left = cases
    counts = Counter()
    found = False
    for budget in (1000, 8000, 60000):
        later = []
        for j, p in enumerate(left):
            if monotonic()-start > 247:
                later.extend(left[j:])
                break
            status, candidate = solve(data[q], p, budget)
            if status == "deferred":
                later.append(p)
                continue
            counts[status] += 1
            if status == "sat":
                print("SAT overlap, joints, role groups, profile, (rows,degrees):",
                      q, t, data[q][0], p, candidate, flush=True)
                later.extend(left[j+1:])
                found = True
                break
        left = later
        if found or not left or monotonic()-start > 247:
            break
    print("overlap, exact joints, total profiles, decisions, remaining, cumulative seconds:",
          q, t, len(cases), dict(counts), len(left), round(monotonic()-start, 2), flush=True)
    if left and not found:
        print("first unresolved:", left[:6], flush=True)
    if (found and t == 0) or monotonic()-start > 247:
        break
```
