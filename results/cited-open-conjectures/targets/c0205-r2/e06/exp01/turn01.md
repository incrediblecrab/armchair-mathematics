```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from math import factorial, prod
from pysat.solvers import Minisat22

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def minimal_masks(ms):
    out = []
    for m in sorted(set(ms), key=int.bit_count):
        if not any((a & m) == a for a in out):
            out.append(m)
    return tuple(sorted(out))

P = [p + (3,) for p in permutations(range(3))]
ID = (0, 1, 2, 3)
PM = {p: tuple(sum(1 << p[i] for i in bits(m)) for m in range(16)) for p in P}
INV = {p: tuple(p.index(i) for i in range(3)) for p in P}
def move_miss(t, p):
    return tuple(p[t[i]] for i in INV[p])
def move_deg(t, p):
    return tuple(t[i] for i in INV[p]) + t[3:]
def move_tree(h, p):
    mp = PM[p]
    return (tuple(mp[h[i]] for i in INV[p]) +
            tuple(sorted((mp[m] for m in h[3:]), key=lambda m: (-m.bit_count(), m))))

misses = [t for t in product(range(4), repeat=3)
          if all(t[i] != i for i in range(3))
          and t == min(move_miss(t, p) for p in P)]
assert len(misses) == 7

def cores(d):
    high = [i for i in range(8) if d[i] > 1]
    ml = [i for i in range(3) if d[i] == 1]
    ul = [i for i in range(3, 8) if d[i] == 1]
    leaves = [1, 2, 4, 8]
    opts = [[m for m in range(1, 16) if m.bit_count() == d[i]] for i in high]
    for hh in product(*opts):
        if len(set(hh)) != len(hh):
            continue
        union = 0
        for m in hh:
            union |= m
        if union != 15:
            continue
        # A triple and a pair covering X intersect once. Three distinct pairs
        # covering four vertices constitute a tree unless they are disconnected;
        # a disconnected simple graph on four without isolates has at most two edges.
        if any(hh[a] > hh[b] for a, b in combinations(range(len(hh)), 2)
               if high[a] >= 3 and high[b] >= 3 and d[high[a]] == d[high[b]]):
            continue
        for a in product(leaves, repeat=len(ml)):
            for b in combinations_with_replacement(leaves, len(ul)):
                h = [0]*8
                for i, m in zip(high + ml + ul, hh + a + b):
                    h[i] = m
                h = tuple(h)
                es = tuple(4*i+j for i in range(8) for j in bits(h[i]))
                indeg = tuple(sum((m >> j) & 1 for m in h) for j in range(4))
                free_aut = prod(factorial(n) for n in Counter(h[3:]).values())
                yield h, es, indeg, free_aut

S8 = [[sum(1 << i for i in s) for s in combinations(range(8), k)] for k in range(3)]
stretch = [sum(1 << (8*i) for i in bits(m)) for m in range(256)]

@lru_cache(None)
def cut_templates(t):
    xx = tuple(15 ^ (1 << i) ^ ((1 << t[i]) if i < 3 else 0) for i in range(4))
    cuts = defaultdict(set)
    for ax in range(16):
        out = 0
        for i in bits(ax):
            out |= xx[i]
        for bx in range(1, 16):
            if (ax | out) & bx:
                continue
            sx = 4 - (ax | bx).bit_count()
            if sx > 2:
                continue
            for ay in range(1, 256):
                if ax.bit_count() + ay.bit_count() < 2:
                    continue
                for sy in S8[2-sx]:
                    if ay & sy:
                        continue
                    by = 255 ^ (ay | sy)
                    if ax & by & 7 or bx.bit_count() + by.bit_count() < 2:
                        continue
                    cuts[ay, bx].add(by)
    return [(ay, bx, tuple(stretch[ay]*by for by in minimal_masks(bys)))
            for (ay, bx), bys in cuts.items()]

def exact(s, vs, k):
    for a in combinations(vs, k+1):
        s.add_clause([-v for v in a])
    for a in combinations(vs, len(vs)-k+1):
        s.add_clause(list(a))

class Margins:
    def __init__(self, d):
        self.s = Minisat22()
        self.top = 64
        self.feas = {0: True}
        self.rect = {}
        self.group = {}
        for i in range(8):
            exact(self.s, [1+8*i+j for j in range(8) if j != i], 4-d[i])
            exact(self.s, [1+8*j+i for j in range(8) if j != i], 3-int(i < 3))
        assert self.s.solve()

    def new(self):
        self.top += 1
        return self.top

    def feasible(self, z):
        if z not in self.feas:
            self.feas[z] = self.s.solve(assumptions=[-1-i for i in bits(z)])
        return self.feas[z]

    def disjunction(self, zs):
        if 0 in zs:
            return 0
        zs = minimal_masks(zs)
        assert zs
        if zs not in self.group:
            opts = []
            for z in zs:
                if z not in self.rect:
                    q = self.rect[z] = self.new()
                    for i in bits(z):
                        self.s.add_clause([-q, -1-i])
                opts.append(self.rect[z])
            if len(opts) == 1:
                self.group[zs] = opts[0]
            else:
                q = self.group[zs] = self.new()
                self.s.add_clause([-q] + opts)
        return self.group[zs]

DELS = [(s, sum(1 << i for i in s)) for k in range(3)
        for s in combinations(range(12), k)]

def reach(rows, u, live):
    seen = front = 1 << u
    while front:
        out = 0
        for i in bits(front):
            out |= rows[i]
        front = out & live & ~seen
        seen |= front
    return seen

def bad_cut(rows):
    for _, sm in DELS:
        live = 4095 ^ sm
        for u in bits(live):
            a = reach(rows, u, live)
            if a != live:
                return a, live ^ a
    return None

def certificate(rows):
    edges = [(i,j) for i in range(12) for j in bits(rows[i])]
    deg = [(sum((r >> i) & 1 for r in rows), rows[i].bit_count()) for i in range(12)]
    assert (3,3) not in deg and not any(i == j for i,j in edges)
    reach_checks = Counter()
    for s, sm in DELS:
        live = 4095 ^ sm
        assert all(reach(rows, u, live) == live for u in bits(live))
        reach_checks[len(s), live.bit_count()] += 1
    witnesses = []
    for i,j in edges:
        rows[i] ^= 1 << j
        for s, sm in DELS:
            if sm & ((1 << i) | (1 << j)):
                continue
            a = reach(rows, i, 4095 ^ sm)
            if not (a >> j) & 1:
                witnesses.append(((i,j), s, tuple(bits(a))))
                break
        else:
            raise AssertionError(("removable", i, j))
        rows[i] ^= 1 << j
    print("HIT arcs", edges, "degree pairs (in,out)", deg)
    print("all-source reachability (#deleted,#reachable): #deletion sets", dict(reach_checks))
    print("(arc, deleted vertices, reachable from tail)", witnesses, flush=True)

def strong_completion(M, t, h, assumptions):
    guard = 0
    while True:
        model = {v for v in M.s.get_model() if 0 < v <= 64}
        rows = [15 ^ (1 << i) for i in range(4)] + list(h)
        for i, j in enumerate(t):
            rows[i] ^= 1 << j
            rows[i] |= 1 << (4+i)
        for v in model:
            i,j = divmod(v-1, 8)
            if i != j:
                rows[4+i] |= 1 << (4+j)
        cut = bad_cut(rows)
        if cut is None:
            certificate(rows)
            return True
        a,b = cut
        clause = [1+8*i+j for i in bits(a >> 4) for j in bits(b >> 4)]
        if not clause:
            break
        if not guard:
            guard = M.new()
        M.s.add_clause([-guard] + clause)
        if not M.s.solve(assumptions=assumptions+[guard]):
            break
    if guard:
        M.s.add_clause([-guard])
    return False

def run(profile, expected):
    counts, weights = [0]*5, [0]*5
    ds = sorted({d for d in permutations(profile)
                 if d[3:] == tuple(sorted(d[3:], reverse=True))})
    for d in ds:
        M = Margins(d)
        hs = list(cores(d))
        for t in misses:
            st = [p for p in P if move_miss(t,p) == t]
            if d != min(move_deg(d,p) for p in st):
                continue
            st = [p for p in st if p != ID and move_deg(d,p) == d]
            req = [1+t.count(i) for i in range(4)]
            cross = [0]*32
            rects = []
            for ay, bx, zs in cut_templates(t):
                zs = tuple(z for z in zs if M.feasible(z))
                if zs:
                    bit = 1 << len(rects)
                    rects.append(zs)
                    for i in bits(ay):
                        for j in bits(bx):
                            cross[4*i+j] |= bit

            @lru_cache(maxsize=32768)
            def witness_var(mask):
                zs = set()
                for i in bits(mask):
                    zs.update(rects[i])
                    if 0 in zs:
                        return 0
                return M.disjunction(zs)

            for h, es, indeg, free_aut in hs:
                same = 1
                for p in st:
                    moved = move_tree(h,p)
                    if moved < h:
                        break
                    same += moved == h
                else:
                    w = 720 // (same * free_aut)
                    stage = 0
                    if all(indeg[i] >= req[i] for i in range(4)):
                        ms = [cross[e] for e in es]
                        occupied = multiple = 0
                        for m in ms:
                            multiple |= occupied & m
                            occupied |= m
                        single = occupied ^ multiple
                        stage = 1
                        if all(single & m for m in ms):
                            aa = sorted({witness_var(single & m) for m in ms} - {0})
                            stage = 2
                            if M.s.solve(assumptions=aa):
                                stage = 3
                                if strong_completion(M,t,h,aa):
                                    stage = 4
                    counts[stage] += 1
                    weights[stage] += w
                    if stage == 4:
                        print("first hit in", profile, "miss", t, "H row masks", h, flush=True)
                        return True
            witness_var.cache_clear()
        M.s.delete()
    assert sum(weights) == expected, (sum(weights), expected)
    print("profile", profile, "orbit total", sum(counts), "labelled total", sum(weights))
    print("stages: X indegree fail / some edge lacks a margin-feasible cut / "
          "simultaneous witnesses UNSAT / no strongly 3-connected completion / hit")
    print("orbits", counts, "labelled with fixed F", weights, flush=True)
    return False

# Labelled checksum: choose connector tails, their X-incidences, leaf
# attachments, and one of the 27 internal X digraphs, with F fixed.
if not run((3,2,1,1,1,1,1,1), 56*12*4**6*27):
    run((2,2,2,1,1,1,1,1), 56*16*6*4**5*27)
```
