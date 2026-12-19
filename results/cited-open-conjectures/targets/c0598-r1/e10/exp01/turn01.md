```python
from itertools import combinations, islice
from collections import Counter
from time import monotonic
from pysat.solvers import Minisat22

start = monotonic()
pairs = lambda vs: list(combinations(vs, 2))

def edge(u, v):
    return (u, v) if u < v else (v, u)

def seed(labels):
    p, e = labels[:7], labels[7:]
    optional = [edge(u, v) for u, v in pairs(e)]
    on = {edge(u, v) for u, v in zip(p, p[1:])}
    on.update(edge(p[i], e[i]) for i in range(5))
    on.update(edge(p[6], x) for x in e)
    fixed = {edge(u, v): edge(u, v) in on for u, v in pairs(labels)
             if edge(u, v) not in optional}
    return fixed, optional

def adjacency(n, edges):
    a = [0] * n
    for u, v in edges:
        a[u] |= 1 << v
        a[v] |= 1 << u
    return a

def paths8(a):
    def extend(p, room):
        v = p[-1]
        if len(p) == 8:
            if p[0] < v:
                yield p
            return
        choices = room & a[v]
        newroom = room & ~((1 << v) | a[v])
        while choices:
            bit = choices & -choices
            choices ^= bit
            yield from extend(p + (bit.bit_length() - 1,), newroom)
    for v in range(len(a)):
        yield from extend((v,), ((1 << len(a)) - 1) ^ (1 << v))

def subset_path_count(a, k, stop_first=False):
    count = 0
    for sub in combinations(range(len(a)), k):
        s = sum(1 << v for v in sub)
        deg = [(a[v] & s).bit_count() for v in sub]
        if deg.count(1) != 2 or deg.count(2) != k - 2:
            continue
        seen = front = 1 << sub[0]
        while front:
            b = front & -front
            front ^= b
            new = a[b.bit_length() - 1] & s & ~seen
            front |= new
            seen |= new
        if seen == s:
            count += 1
            if stop_first:
                break
    return count

old = tuple(range(12))
of, oo = seed(old)
alive = set()
for m in range(1024):
    a = adjacency(12, [p for p in of if of[p]] +
                  [p for i, p in enumerate(oo) if m >> i & 1])
    invalid = next(paths8(a), None) is not None
    assert invalid == bool(subset_path_count(a, 8, True))
    if not invalid:
        alive.add(m)
print("single seeds:", len(alive), "live;", 1024-len(alive), "rejected",
      "live by edge count:", sorted(Counter(m.bit_count() for m in alive).items()),
      flush=True)

class Union:
    def __init__(self, reuse):
        self.reuse = reuse
        self.n = 16 if reuse else 17
        exits = (0, 12, 13, 14, 15) if reuse else tuple(range(12, 17))
        nf, no = seed(tuple(range(1, 8)) + exits)
        fixed = dict(of)
        for p, flag in nf.items():
            assert p not in fixed or fixed[p] == flag
            fixed[p] = flag
        self.base = [p for p in fixed if fixed[p]]
        self.free = [p for p in pairs(range(self.n)) if p not in fixed]
        self.var = {p: i+1 for i, p in enumerate(self.free)}
        self.ov = [self.var[p] for p in oo]
        self.nv = [self.var[p] for p in no]
        self.cross = sorted(set(self.free) - set(oo) - set(no))
        assert len(self.cross) == (16 if reuse else 25)
        self.s = Minisat22()
        q = len(self.free)
        self.s.add_clause([q, -q])
        self.cuts = self.models = 0
        self.ban(set(range(1024)) - alive)

    @staticmethod
    def lits(vs, m):
        return [v if m >> i & 1 else -v for i, v in enumerate(vs)]

    def ban(self, masks):
        for m in sorted(masks):
            self.s.add_clause([-x for x in self.lits(self.nv, m)])

    def find(self, m, target=None):
        assumptions = self.lits(self.ov, m)
        if target is not None:
            assumptions += self.lits(self.nv, target)
        while self.s.solve(assumptions=assumptions):
            self.models += 1
            pos = {v for v in self.s.get_model() if v > 0}
            a = adjacency(self.n, self.base + [p for p in self.free if self.var[p] in pos])
            found = False
            for path in islice(paths8(a), 64):
                found = True
                clause = []
                for i, j in combinations(range(8), 2):
                    v = self.var.get(edge(path[i], path[j]))
                    if v is not None:
                        clause.append(-v if j == i+1 else v)
                assert all((abs(x) in pos) == (x < 0) for x in clause)
                self.s.add_clause(clause)
                self.cuts += 1
            if not found:
                nxt = sum(1 << i for i, v in enumerate(self.nv) if v in pos)
                cross = tuple(p for p in self.cross if self.var[p] in pos)
                return nxt, self.reuse, cross, a
        return None

systems = [Union(True), Union(False)]
def lookup(m, target=None):
    for sys in systems:
        ans = sys.find(m, target)
        if ans is not None:
            return ans
    return None

witness = {}
round_sizes = [len(alive)]
while alive:
    dead = set()
    for i, m in enumerate(sorted(alive), 1):
        if m not in witness or witness[m][0] not in alive:
            ans = lookup(m)
            if ans is None:
                dead.add(m)
            else:
                assert ans[0] in alive
                witness[m] = ans
        if i % 128 == 0:
            print("round", len(round_sizes), "screened", i, "dead so far", len(dead),
                  "elapsed", round(monotonic()-start, 1), flush=True)
    print("round", len(round_sizes), "deleted", len(dead),
          "deleted-mask bitset (bit m = mask m)", hex(sum(1 << m for m in dead)),
          flush=True)
    if not dead:
        break
    alive -= dead
    round_sizes.append(len(alive))
    for sys in systems:
        sys.ban(dead)

print("round sizes", round_sizes)
print("fixed-point mask bitset", hex(sum(1 << m for m in alive)))
if alive:
    # Prefer a reproducible one-mask target if one exists.
    for m in sorted(alive, key=lambda x: (x.bit_count(), x)):
        ans = witness[m] if witness[m][0] == m else lookup(m, m)
        if ans is not None:
            witness[m] = ans
            break
    cycles = set()
    for m in sorted(alive):
        seq, at = [], {}
        while m not in at:
            at[m] = len(seq)
            seq.append(m)
            m = witness[m][0]
        cycle = seq[at[m]:]
        j = cycle.index(min(cycle))
        cycles.add(tuple(cycle[j:] + cycle[:j]))
    cycle = min(cycles, key=lambda c: (len(c), sum(m.bit_count() for m in c), c))
    print("selected cycle", cycle)
    for m in cycle:
        nxt, reuse, cross, a = witness[m]
        p8 = subset_path_count(a, 8)
        assert p8 == 0
        full = (1 << len(a)) - 1
        dom = None
        for d in range(1, len(a)+1):
            for vertices in combinations(range(len(a)), d):
                cover = 0
                for v in vertices:
                    cover |= a[v] | (1 << v)
                if cover == full:
                    dom = vertices
                    break
            if dom is not None:
                break
        print("arc", m, "->", nxt, "reuse", reuse, "extra cross edges", cross,
              "edges", sum(x.bit_count() for x in a)//2,
              "induced P7/P8", (subset_path_count(a, 7), p8),
              "minimum dominating set", dom)
print("CEGAR (reuse, models, ordered-path cuts)",
      [(s.reuse, s.models, s.cuts) for s in systems],
      "seconds", round(monotonic()-start, 2))
```
