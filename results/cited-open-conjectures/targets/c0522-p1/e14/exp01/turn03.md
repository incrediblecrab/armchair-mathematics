```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

start = monotonic()
E = list(combinations(range(5), 2))
pairs = [(1 << a) | (1 << b) for a, b in E]
rows = [[i for i in range(32) if i.bit_count() == k] for k in range(6)]
perms = [[sum(1 << p[i] for i in range(5) if m >> i & 1) for m in range(32)]
         for q in permutations(range(1, 5)) for p in [(0,) + q]]

def bits(m):
    while m:
        a = m & -m
        yield a
        m ^= a

def sub(m, n):
    if 0 <= n <= m.bit_count():
        for q in combinations(bits(m), n):
            yield sum(q)

@lru_cache(24000)
def sig(e, C):
    if not C:
        return tuple(int(i.bit_count() % 2 == 0 and not (e and i == e))
                     for i in range(32))
    old = sig(e, C[:-1])
    shift = 1 << (len(C)-1)
    ans = list(old)
    for i in range(1, 32):
        v = 0
        for a in bits(i & ~C[-1]):
            v |= old[i ^ a]
        ans[i] |= v << shift
    return tuple(ans)

@lru_cache(None)
def disj(n, q):
    return sum(1 << j for j in range(1 << n) if not j & q)

@lru_cache(None)
def necessary(e, I, C, b):
    F = sig(e, C)[I]
    normal = sig(0, C)
    if not normal[I] & ~F:
        return False
    if b == 6 and F >> ((1 << len(C))-1) & 1:
        return False
    for q in range(1 << len(C)):
        k = I.bit_count() + q.bit_count()
        if k <= 5:
            take = disj(len(C), q)
            for J in rows[k]:
                if not (((normal[J] & take) << q) & ~F):
                    return False
    return True

def passes(e, C):
    active = tuple(sorted((30,) + tuple(c for c in C if c & e)))
    A = e
    for a in range(5):
        if A.bit_count() + 6 + len(active) >= 12:
            break
        A |= 1 << a
    for I in range(32):
        if I & ~A or I & e != e:
            continue
        for d in range(max(0, 6-I.bit_count()), min(len(active), 12-I.bit_count())+1):
            b = 12-I.bit_count()-d
            if any(necessary(e, I, choice, b)
                   for choice in set(combinations(active, d))):
                return True
    return False

def matrices(cap=(3,2,2,2,2), lo=1, C=()):
    yield C
    for c in range(lo, 31):
        nc = tuple(v - ((c >> i) & 1) for i, v in enumerate(cap))
        if min(nc) >= 0:
            yield from matrices(nc, c, C+(c,))

# Turn 1 ruled out every nonempty H[A]. Rebuild its clique branch rather
# than relying on any file from another run.
seen, profiles = set(), []
for C in matrices():
    if C in seen:
        continue
    seen.update(tuple(sorted(p[c] for c in C)) for p in perms)
    if all(passes(e, C) for e in pairs):
        profiles.append(C)
print("Rebuilt profiles:", list(enumerate(profiles)), flush=True)
assert len(profiles) == 23

class Test:
    def __init__(self, C):
        self.cols = (30,) + (31,)*6 + C
        self.n = len(self.cols)
        self.ng = [sum(1 << j for j,c in enumerate(self.cols) if not c >> i & 1)
                   for i in range(5)]
        self.pool = IDPool()
        self.cl = []
        self.one = self.pool.id("true")
        self.add(self.one)
        self.seenR, self.needed = set(), set()
        self.cover = lru_cache(None)(self._cover)
        self.options = []

    def add(self, *lits):
        self.cl.append(list(lits))

    def pred(self, m):
        if m == 0:
            return self.one
        self.needed.add(m)
        return self.pool.id(('p', m))

    def _cover(self, I, R, e):
        if not I:
            return frozenset((R,))
        a = I & -I
        T = I ^ a
        ans = set()
        for b in bits(T):
            if a+b != e:
                ans.update(self.cover(T^b, R, e))
        for b in bits(R & self.ng[a.bit_length()-1]):
            ans.update(self.cover(T, R^b, e))
        return frozenset(ans)

    def universal(self, R):
        if R in self.seenR:
            return
        self.seenR.add(R)
        for I in sub(31, 12-R.bit_count()):
            self.add(*(self.pred(m) for m in self.cover(I, R, 0)))

    def internal(self):
        for e in pairs:
            A = e
            R = sum(1 << j for j,c in enumerate(self.cols) if c & e)
            for a in range(5):
                if A.bit_count()+R.bit_count() >= 12:
                    break
                A |= 1 << a
            opts = []
            for s in range(2, A.bit_count()+1):
                for I in sub(A, s):
                    if I & e != e:
                        continue
                    for T in sub(R, 12-s):
                        F = self.cover(I, T, e)
                        if 126 in F or not self.cover(I, T, 0)-F:
                            continue
                        w = self.pool.id(('w', e, I, T))
                        opts.append(w)
                        for m in F:
                            self.add(-w, -self.pred(m))
                        for sz in range(7, T.bit_count()+1):
                            for Z in sub(T, sz):
                                self.universal(Z)
            self.options.append(len(opts))
            self.add(*opts)
        B, O = 127, ((1 << self.n)-1)^127
        for d in range(3):
            for D in sub(O, d):
                for b in range(7-d, 8):
                    for T in sub(B, b):
                        self.universal(T | D)
        self.add(self.pred(126))

    def g(self, a, b):
        return self.pool.id(('g', min(a,b), max(a,b)))

    def graph(self):
        for j,c in enumerate(self.cols):
            cap = 9-c.bit_count()
            lits = [-self.g(j,k) for k in range(self.n) if k != j]
            if cap < len(lits):
                self.cl.extend(CardEnc.atmost(lits, cap, vpool=self.pool,
                                              encoding=EncType.seqcounter).clauses)
        for a,b in [(1,2),(3,4),(5,6)]:
            self.add(self.g(a,b))
        built = {0}
        def build(m):
            if m in built:
                return
            built.add(m)
            p = self.pred(m)
            a = 1 << (m.bit_length()-1)
            i = a.bit_length()-1
            terms = []
            for b in bits(m^a):
                edge = self.g(i,b.bit_length()-1)
                tail = m^a^b
                if not tail:
                    z = edge
                else:
                    build(tail)
                    t = self.pred(tail)
                    z = self.pool.id(('term',m,b))
                    self.add(-z,edge)
                    self.add(-z,t)
                    self.add(z,-edge,-t)
                terms.append(z)
                self.add(-z,p)
            self.add(-p,*terms)
        for m in list(self.needed):
            build(m)

    def solve(self, budget, graph=False):
        with Solver(name='g4', bootstrap_with=self.cl) as solver:
            solver.conf_budget(budget)
            r = solver.solve_limited()
            model = None
            if graph and r:
                pos = set(v for v in solver.get_model() if v > 0)
                model = tuple(sum(1 << j for j in range(i+1,self.n)
                                  if self.g(i,j) not in pos) for i in range(self.n))
            return r, solver.accum_stats()['conflicts'], model

out = Counter()
for i, C in enumerate(profiles):
    t = Test(C)
    t.internal()
    a, ac, _ = t.solve(4000)
    b, bc, model = '-', 0, None
    if a is not False:
        t.graph()
        b, bc, model = t.solve(4000, True)
    print(i, "options", t.options, "shared PM", a, "graph", b,
          "conflicts", ac, bc, "upper exterior H masks", model,
          "sec", round(monotonic()-start,1), flush=True)
    out[a,b] += 1
    t.cover.cache_clear()
print("totals", dict(out))
```
