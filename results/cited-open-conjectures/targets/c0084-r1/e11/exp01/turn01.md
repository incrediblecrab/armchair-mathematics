```python
from collections import Counter, defaultdict
from functools import cache
from math import factorial, prod

def word(s):
    return tuple(map(int, s))

def text(u):
    return ''.join(map(str, u)) or 'e'

class Star:
    def __init__(self, n):
        self.n = n
        self.J = tuple(i for i in range(n) if i != 2)
        self.o = tuple(int(i == 2) for i in range(n))
        self.rho = (1,) * n

    def s(self, i, p):
        k = p[i]
        if not k:
            return p
        v = list(p)
        if i == 2:
            for j in self.J:
                v[j] += k
        else:
            v[2] += k
        v[i] = -k
        return tuple(v)

    def act(self, u, p=None):
        if p is None:
            p = self.o
        for i in reversed(u):
            p = self.s(i, p)
        return p

    @cache
    def rep(self, p):
        if p == self.o:
            return ()
        i = next(i for i, k in enumerate(p) if k < 0)
        return (i,) + self.rep(self.s(i, p))

    def root_step(self, i, v):
        v[i] = (sum(v[j] for j in self.J) if i == 2 else v[2]) - v[i]

    def label(self, b, j):
        u = self.rep(b)
        v = [int(i == u[j]) for i in range(self.n)]
        for i in reversed(u[:j]):
            self.root_step(i, v)
        return tuple(v)

    @cache
    def fixed_bit(self, p, i):
        # If s_i fixes p=d.o, then d^{-1} alpha_i is a simple leaf root.
        v = [int(j == i) for j in range(self.n)]
        for j in self.rep(p):
            self.root_step(j, v)
        assert v.count(1) == 1 and v.count(0) == self.n - 1
        j = v.index(1)
        assert j in self.J
        return 1 << j

    @cache
    def down(self, p):
        # Entry j is the result of deleting letter j from rep(p), as
        # (minimal coset point, exact right parabolic factor bitmask).
        if p == self.o:
            return ()
        i = self.rep(p)[0]
        c = self.s(i, p)
        return ((c, 0),) + tuple(
            (self.s(i, a), m) if a[i] else (a, m ^ self.fixed_bit(a, i))
            for a, m in self.down(c)
        )

    def interval(self, u):
        V = {self.o}
        for i in reversed(u):
            V.update([self.s(i, a) for a in V if a[i]])
        return V

    def leq(self, a, b):
        for i in self.rep(b):
            if a[i] < 0:
                a = self.s(i, a)
        return a == self.o

    def analyze(self, u):
        assert len(self.rep(self.act(u))) == len(u)
        V = self.interval(u)
        bylen = sorted(V, key=lambda a: (len(self.rep(a)), self.rep(a)))
        q = {a: len(self.rep(a)) - len(u) for a in V}
        up = {a: [] for a in V}
        for b in bylen:
            for j, (a, m) in enumerate(self.down(b)):
                q[a] += 1
                if m == 0:
                    up[a].append((b, j))
        assert min(q.values()) >= 0 and q[self.act(u)] == 0
        # Any witness lifts to a maximal witness of the same degree (6.1).
        # Propagate down all quotient reflection edges, not just maximal edges.
        wit = {a: a for a in bylen if q[a] > 0}
        for b in reversed(bylen):
            if b in wit:
                for a, _ in self.down(b):
                    wit.setdefault(a, wit[b])
        return bylen, q, up, wit

def audit_full(g, u, data):
    # Independent unrestricted computation: regular-weight orbit, full subword
    # interval, every inversion reflection at every vertex, no projection.
    V, q, up, _ = data
    top = u + g.J
    F = {g.rho: ()}
    for i in reversed(top):
        for p, v in tuple(F.items()):
            if p[i] > 0:
                F.setdefault(g.s(i, p), (i,) + v)
    assert len(F) == len(V) * (1 << len(g.J))
    @cache
    def down(p):
        if p == g.rho:
            return ()
        i = next(i for i, k in enumerate(p) if k < 0)
        c = g.s(i, p)
        return (c,) + tuple(g.s(i, a) for a in down(c))
    d = {p: len(v) for p, v in F.items()}
    mx = {g.act(g.rep(a) + g.J, g.rho): a for a in V}
    actual = defaultdict(set)
    for p in F:
        for a in down(p):
            d[a] += 1
            if a in mx and p in mx:
                actual[mx[a]].add(mx[p])
    assert all(d[p] == len(top) + q[g.act(v)] for p, v in F.items())
    assert all(actual[a] == {b for b, j in up[a]} for a in V)
    down.cache_clear()
    return len(F), dict(sorted(Counter(d.values()).items()))

def certificate(g, u, a, data):
    V, q, up, wit = data
    L = len(u) + len(g.J)
    neighbors = {b for b, j in up[a]}
    z = next((b for b in V if q[b] > 0 and b not in neighbors
              and b != a and g.leq(a, b)), wit.get(a))
    assert z is None or (g.leq(a, z) and q[z] > 0)
    return {
        'minimal_words_append_01345': {'w': text(u), 'x': text(g.rep(a)),
                                      'z': None if z is None else text(g.rep(z))},
        'length_w': L, 'degree_x': L + q[a],
        'degree_z': None if z is None else L + q[z],
        'all_up_maximal_(minimal_word,length,degree,left_root)': [
            (text(g.rep(b)), len(g.rep(b)) + len(g.J), L + q[b], g.label(b, j))
            for b, j in up[a]]
    }

old, new = Star(5), Star(6)
u0 = word('2102452102432102')
first = new.analyze(u0)
V, q, up, wit = first
print('EXPLICIT TOP', text(u0), 'maximal cosets', len(V),
      'full interval size and unrestricted degree histogram', audit_full(new, u0, first))
for xs in ('423102', '425102'):
    a = new.act(word(xs))
    print('EXPLICIT START', xs, 'below top', a in q)
    if a in q:
        print(certificate(new, u0, a, first))
        print('logged witness lifts (word,above start,degree):',
              [(zs, new.leq(a, b), 21 + q[b]) for zs in ('40232102', '40252102')
               if (b := new.act(word(zs))) in q])

# Reconstruct the 144 old pairs rather than assuming a list of their words.
def signature(g, p):
    return p[2], tuple(sorted(p[i] for i in g.J))

front = {signature(old, old.o): old.o}
for depth in range(22):
    nxt = {}
    for p in front.values():
        for i, k in enumerate(p):
            if k > 0:
                b = old.s(i, p)
                nxt.setdefault(signature(old, b), b)
    front = nxt

seeds = []
labeled = 0
for p in front.values():
    u = old.rep(p)
    V, q, up, _ = old.analyze(u)
    xs = []
    for a in V:
        if q[a] != 0:
            continue
        det = [(b, j) for b, j in up[a] if q[b] > 0]
        if len(det) == 1 and all(old.label(*det[0])):
            xs.append(old.rep(a))
    if xs:
        mult = factorial(4) // prod(factorial(n) for n in
                                     Counter(p[i] for i in old.J).values())
        labeled += mult * len(xs)
        seeds.append((u, xs))
        print('OLD SEED', text(u), 'top orbit size', mult, 'starts', list(map(text, xs)))
print('Reconstructed labeled full-support sole-detector pairs:', labeled, flush=True)

def splits(v, leaf, proper):
    positions = [j for j, i in enumerate(v) if i == leaf]
    end = 1 << len(positions)
    for mask in range(1 if proper else 0, end - (1 if proper else 0)):
        t = list(v)
        for k, j in enumerate(positions):
            if mask & (1 << k):
                t[j] = 5
        yield tuple(t)

def run_family(name, sources):
    # Identify isomorphic tops; transport all requested starts with the top.
    jobs = {}
    raw = 0
    for v, xs in sources:
        for leaf in old.J:
            if v.count(leaf) < 2:
                continue
            lift = {t for x in xs for t in splits(x, leaf, False)}
            for u in splits(v, leaf, True):
                raw += 1
                p = new.act(u)
                perm = {i: j for i, j in zip(sorted(new.J, key=lambda i: (p[i], i)), new.J)}
                perm[2] = 2
                U = tuple(perm[i] for i in u)
                key = new.act(U)
                stored, direct, lens = jobs.setdefault(key, (U, set(), set()))
                direct.update(new.act(tuple(perm[i] for i in t)) for t in lift)
                lens.update(map(len, xs))
    stats, detstats = Counter(), Counter()
    retained = {}
    for U, direct, lens in jobs.values():
        data = new.analyze(U)
        V, q, up, wit = data
        for a in sorted(V, key=lambda a: (a not in direct, len(new.rep(a)) not in lens)):
            k = len(new.rep(a))
            group = 'split start' if a in direct else 'other same gap' if k in lens else 'other gap'
            if q[a] > 0:
                stats[group, 'positive start'] += 1
                continue
            if a not in wit:
                stats[group, 'zero throughout'] += 1
                continue
            det = [b for b, j in up[a] if q[b] > 0]
            covers = sum(len(new.rep(b)) == k + 1 for b in det)
            stats[group, 'zero with witness'] += 1
            detstats[group, covers, len(det) - covers] += 1
            if not det:
                print('CANDIDATE', name, certificate(new, U, a, data), flush=True)
                print('CANDIDATE FULL AUDIT', audit_full(new, U, data), flush=True)
                return True
            score = (covers, len(det), len(up[a]))
            if group not in retained or score < retained[group][0]:
                retained[group] = (score, certificate(new, U, a, data))
    print('FAMILY', name, 'proper split words generated', raw, 'top orbits', len(jobs))
    print('start classifications', dict(sorted(stats.items())))
    print('eligible by (group, detecting covers, detecting noncovers)', dict(sorted(detstats.items())))
    for group, (_, cert) in sorted(retained.items()):
        print('RETAINED', group, cert)
    print(flush=True)
    return False

found = run_family('length-22 full-support seeds', seeds)
if not found:
    run_family('logged length-16 near miss',
               [(word('2102432102432102'), [word('423102')])])
```
