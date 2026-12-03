```python
from itertools import combinations, permutations
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

A = tuple(range(8))
B = tuple(range(8, 16))
T = (16, 17, 18)
R, C = B + T, A + T
V = (1 << 19) - 1
E = [(u, v) for u in R for v in C if u != v]
ER = {u: sum(1 << i for i, (x, y) in enumerate(E) if x == u) for u in R}
EC = {v: sum(1 << i for i, (x, y) in enumerate(E) if y == v) for v in C}

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def mask(it):
    return sum(1 << i for i in it)

def perm(p, s):
    return sum(((p >> s[i]) & 1) << i for i in range(3))

def rep(a, b):
    return min((perm(x, s), perm(y, s))
               for x, y in ((a, b), (b, a)) for s in permutations(range(3)))

orbits = {}
for a in range(8):
    for b in range(8):
        r = rep(a, b)
        orbits[r] = orbits.get(r, 0) + 1
assert len(orbits) == 13 and sum(orbits.values()) == 64

def fixed(a, b):
    arcs = set()
    for side, p in enumerate((a, b)):
        off = 8 * side
        base = [0] * 3
        for j in range(3):
            i = max(i for i in range(3) if i != j)
            base[i] |= p & (1 << j)
        for i in range(3):
            for x in range(8):
                if x & (1 << i):
                    continue
                u, v = off + x, off + (x ^ (1 << i))
                if x != base[i]:
                    arcs.update(((u, v), (v, u)))
                elif side == 0:
                    arcs.update(((u, 16+i), (v, 16+i)))
                else:
                    arcs.update(((16+i, u), (16+i, v)))
    assert len(arcs) == 48 and not arcs.intersection(E)
    return arcs

def rows(arcs):
    d, rev = [0]*19, [0]*19
    for u, v in arcs:
        d[u] |= 1 << v
        rev[v] |= 1 << u
    return d, rev

def reachable(d, start, live):
    seen = todo = 1 << start
    while todo:
        b = todo & -todo
        todo ^= b
        new = d[b.bit_length()-1] & live & ~seen
        todo |= new
        seen |= new
    return seen

DELS = [mask(s) for j in range(3) for s in combinations(range(19), j)]
assert len(DELS) == 191

def failed_cuts(d, rev):
    cuts = set()
    for s in DELS:
        live = V ^ s
        start = (live & -live).bit_length()-1
        f = reachable(d, start, live)
        if f != live:
            cuts.add((f, live ^ f))
        g = reachable(rev, start, live)
        if g != live:
            cuts.add((live ^ g, g))
    return cuts

def verify_heavies(d, selected):
    cert = {}
    for i in bits(selected):
        u, v = E[i]
        d[u] ^= 1 << v
        for s in DELS:
            if s & ((1 << u) | (1 << v)):
                continue
            U = reachable(d, u, V ^ s)
            if not (U >> v) & 1:
                cert[i] = (s, U)
                break
        d[u] ^= 1 << v
    return cert

def rectangles(d, rev):
    # Enumerate both allowed types of shore and all placements of the separator.
    out = set()
    for reverse, (shore, adj) in enumerate(((R, d), (C, rev))):
        for size in range(2, len(shore)+1):
            for vs in combinations(shore, size):
                side = mask(vs)
                ext = 0
                for v in vs:
                    ext |= adj[v]
                ext &= ~side
                k = 2 - ext.bit_count()
                if k < 0:
                    continue
                for more in combinations(bits(V & ~(side | ext)), k):
                    other = V ^ (side | ext | mask(more))
                    U, W = (other, side) if reverse else (side, other)
                    I, J = U & mask(R), W & mask(C)
                    if I and J:
                        out.add((I, J))
    return out

class Trial:
    def __init__(self, a, b):
        self.light = fixed(a, b)
        d, rev = rows(self.light)
        rm = {u: 4-d[u].bit_count() for u in R}
        cm = {v: 4-rev[v].bit_count() for v in C}
        assert sum(rm.values()) == sum(cm.values()) == 20
        # Independently check the two expansion premises of the shore rule.
        for shore, adj in ((A, d), (B, rev)):
            for size in range(1, 9):
                for vs in combinations(shore, size):
                    nbr = 0
                    for v in vs:
                        nbr |= adj[v]
                    assert (nbr & ~mask(vs)).bit_count() >= 3
        dom = [set() for _ in E]
        for I, J in rectangles(d, rev):
            rs, cs = list(bits(I)), list(bits(J))
            rtot, ctot = sum(rm[u] for u in rs), sum(cm[v] for v in cs)
            if rtot + ctot > 21:
                continue  # At least rtot-(20-ctot) selected arcs must cross.
            cross = 0
            jmask = sum(EC[v] for v in cs)
            for u in rs:
                cross |= ER[u] & jmask
            possible = cross
            for ids, line, deg in ((rs, ER, rm), (cs, EC, cm)):
                for w in ids:
                    need = deg[w] - (line[w] & ~cross).bit_count()
                    if need >= 2:
                        possible = 0
                        break
                    if need == 1:
                        possible &= line[w]
                if not possible:
                    break
            for i in bits(possible):
                dom[i].add(cross ^ (1 << i))
        self.pool = IDPool(start_from=len(E)+1)
        self.s = Solver(name='g4')
        for line, deg in ((ER, rm), (EC, cm)):
            for w in line:
                enc = CardEnc.equals([i+1 for i in bits(line[w])], deg[w],
                                     vpool=self.pool, encoding=EncType.seqcounter)
                self.s.append_formula(enc.clauses)
        self.full = self.pool.id()
        self.z = []
        blockers = {}
        for i, ds in enumerate(dom):
            keep = []
            for h in sorted(ds, key=lambda x: (x.bit_count(), x)):
                if not any((g & h) == g for g in keep):
                    keep.append(h)
            if not keep:
                self.s.add_clause([-self.full, -(i+1)])
                continue
            z = self.pool.id()
            self.z.append(z)
            self.s.add_clause([-self.full, -(i+1), z])
            self.s.add_clause([-z, i+1])
            flags = []
            for h in keep:
                if h not in blockers:
                    f = blockers[h] = self.pool.id()
                    for j in bits(h):
                        self.s.add_clause([-f, -(j+1)])
                flags.append(blockers[h])
            self.s.add_clause([-z] + flags)
        self.gates = {0: [], 20: [self.full]}
        self.nblock = len(blockers)
        self.ncuts = 0

    def solve(self, k, budget):
        if k > len(self.z):
            return False, None
        if k not in self.gates:
            gate = self.pool.id()
            enc = CardEnc.atleast(self.z, k, vpool=self.pool, encoding=EncType.totalizer)
            for cl in enc.clauses:
                self.s.add_clause([-gate] + cl)
            self.gates[k] = [gate]
        for _ in range(1000):
            self.s.conf_budget(budget)
            ans = self.s.solve_limited(assumptions=self.gates[k])
            if ans is not True:
                return ans, None
            pos = {p for p in self.s.get_model() if 1 <= p <= len(E)}
            selected = mask(p-1 for p in pos)
            assert selected.bit_count() == 20
            d, rev = rows(self.light | {E[i] for i in bits(selected)})
            bad = failed_cuts(d, rev)
            if bad:
                for U, W in bad:
                    assert not any((U >> u) & (W >> v) & 1 for u, v in self.light)
                    self.s.add_clause([i+1 for i, (u, v) in enumerate(E)
                                       if (U >> u) & (W >> v) & 1])
                self.ncuts += len(bad)
                continue
            cert = verify_heavies(d, selected)
            assert len(cert) >= k
            return True, (d, {E[i]: (list(bits(s)), list(bits(U))) for i, (s, U) in cert.items()})
        return None, None

t0 = monotonic()
trials, bounds = {}, {}
best = -1
def record(r, obj):
    global best
    d, cert = obj
    if len(cert) > best:
        best = len(cert)
        print("RECORD", r, "critical heavy", best, "deletions passed", len(DELS),
              "rows", d, "cuts (S,U)", cert, flush=True)

for r, mult in sorted(orbits.items()):
    t = trials[r] = Trial(*r)
    ans, obj = t.solve(20, 30000)
    print("FULL", r, "multiplicity", mult, "eligible cells", len(t.z),
          "blocker flags", t.nblock, "SAT?", ans, flush=True)
    if ans:
        record(r, obj)
        break
    bounds[r] = [-1, min(len(t.z), 19 if ans is False else 20)]

if best < 20:
    for r, t in trials.items():
        lo, hi = bounds[r]
        while lo < hi and monotonic()-t0 < 245:
            k = 0 if lo == -1 else (lo+hi+1)//2
            ans, obj = t.solve(k, 12000)
            if ans is None:
                print("UNKNOWN threshold", r, k, flush=True)
                break
            if ans:
                record(r, obj)
                lo = max(lo, len(obj[1]))
                assert lo <= hi
            else:
                hi = k-1
        bounds[r] = [lo, hi]
        print("BOUNDS", r, lo, hi, "connectivity cuts added", t.ncuts, flush=True)
print("SUMMARY", bounds, "seconds", round(monotonic()-t0, 2), flush=True)
```
