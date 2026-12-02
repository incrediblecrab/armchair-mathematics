```python
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver, NoSuchSolverError

for engine in ("cadical195", "cadical153", "glucose4"):
    try:
        with Solver(name=engine):
            break
    except NoSuchSolverError:
        continue
else:
    raise RuntimeError("No supported SAT solver")

# Literal 1 is true; -1 is false. All gates are equivalences.
class CNF:
    def __init__(self):
        self.top = 1
        self.clauses = [[1]]
        self.xors = {}
        self.majs = {}

    def var(self):
        self.top += 1
        return self.top

    def add(self, *lits):
        if 1 not in lits:
            self.clauses.append([v for v in lits if v != -1])

    def xor(self, a, b):
        sign = 1 if (a > 0) == (b > 0) else -1
        a, b = sorted((abs(a), abs(b)))
        if a == 1:
            return -sign * b
        if a == b:
            return -sign
        key = (a, b)
        if key not in self.xors:
            v = self.xors[key] = self.var()
            self.clauses.extend(([a,b,-v], [-a,-b,-v], [a,-b,v], [-a,b,v]))
        return sign * self.xors[key]

    def maj(self, a, b, c):
        if a == b or a == c: return a
        if b == c: return b
        if a == -b: return c
        if a == -c: return b
        if b == -c: return a
        key = tuple(sorted((a, b, c)))
        if key not in self.majs:
            v = self.majs[key] = self.var()
            for u, w in combinations(key, 2):
                self.add(-v, u, w)
                self.add(v, -u, -w)
        return self.majs[key]

    def lex(self, x, y, equality_ok):
        tail = 1 if equality_ok else -1
        for a, b in zip(reversed(x), reversed(y)):
            tail = self.maj(-a, b, tail)
        return tail

    def rot(self, y, s):
        # y contains y_1,...,y_n; y_n is constant in each residue case.
        wrapped = y[:s] if y[-1] == -1 else [-v for v in y[:s]]
        return [self.xor(y[s-1], v) for v in y[s:] + wrapped]


def instance(n, k, residue, exclude):
    f = CNF()
    # a=4q+r, b=4(q+1)+r. k is the exact number of trailing ones of q.
    # Both ranks start in 0; P is otherwise completely free.
    P = [-1] + [f.var() for _ in range(n-4-k)]
    L = P + [-1] + [1]*k
    R = P + [1] + [-1]*k
    end = [-1, 1] if residue == 1 else [1, -1]
    a, b = L + end, R + end
    m = L + [1, -1] if residue == 1 else R + [-1, 1]

    if exclude:
        for d in range(1, n):
            if n % d == 0:
                # Odd first-block weight is y_d=1. In that case repetition
                # is equivalent to y_i != y_(i-d) for every i>d.
                f.add(-a[d-1], *[-f.xor(a[i], a[i-d]) for i in range(d,n)])

    witnesses = []
    for s in range(1, n):
        ar, br, mr = (f.rot(y, s) for y in (a, b, m))
        f.add(f.lex(a, ar, True))
        f.add(f.lex(b, br, True))
        w = f.var()
        witnesses.append(w)
        # m and its same-prefix endpoint agree through position n-2.
        # Before the rotation reaches their changed bits, a strict
        # comparison in either direction would contradict one requirement.
        h = max(0, n-2-s)
        for u, v in zip(m[:h], mr[:h]):
            f.add(-w, -u, v)
            f.add(-w, u, -v)
        f.add(-w, f.lex(mr[h:], m[h:], False))
    f.add(*witnesses)
    return f, P, a


def word(t, n):
    return format(t ^ (t >> 1), f"0{n}b")

def rank(x):
    parity = value = 0
    for bit in x:
        parity ^= int(bit)
        value = 2*value + parity
    return value

def rotations(x):
    return [x[i:] + x[:i] for i in range(len(x))]

def period_weight(x):
    d = next(i for i in range(1,len(x)+1) if x[i:]+x[:i] == x)
    return d, x[:d].count("1")

def certificate(n, a, exclude):
    b = a+4
    x, y = word(a,n), word(b,n)
    rr = [[rank(z) for z in rotations(word(t,n))] for t in range(a,b+1)]
    assert min(rr[0]) == a and min(rr[4]) == b
    interior = []
    for i in (1,2,3):
        v = min(rr[i])
        assert v < a+i
        interior.append((a+i, rr[i].index(v), v))
    d, wt = period_weight(x)
    assert not exclude or d == n or wt % 2 == 0
    distances = [sum(u != v for u,v in zip(x,z)) for z in rotations(y)]
    assert distances[0] == 2 and min(distances) == 2
    print(dict(n=n, words=(x,y), ranks=(a,b),
               endpoint_rotation_ranks=(rr[0],rr[4]),
               interior_rank_shift_lowered=interior, period=d,
               root=x[:d], root_weight=wt, relative_distances=distances),
          flush=True)

def brute(n, exclude):
    minima = []
    for t in range(1, 1 << (n-1)):
        x = word(t,n)
        if min(map(rank, rotations(x))) == t:
            minima.append(t)
    hits = set()
    for a,b in zip(minima,minima[1:]):
        d, w = period_weight(word(a,n))
        if b-a == 4 and not (exclude and d < n and w % 2):
            hits.add(a)
    return hits


start = monotonic()
deadline = start + 255

def search(n, exclude, control=False):
    hits = set()
    cells = 0
    for k in range(n-3):
        for r in (1,2):
            f, P, bits = instance(n,k,r,exclude)
            with Solver(name=engine, bootstrap_with=f.clauses) as solver:
                while True:
                    if monotonic() >= deadline:
                        print("INCOMPLETE", dict(n=n, completed_cells=cells,
                              next_k=k, next_residue=r), flush=True)
                        return False
                    solver.conf_budget(3000)
                    ans = solver.solve_limited()
                    if ans is None:
                        continue
                    if not ans:
                        break
                    positive = {v for v in solver.get_model() if v > 0}
                    val = lambda v: (abs(v) in positive) == (v > 0)
                    a = 0
                    for v in bits:
                        a = 2*a + int(val(v))
                    assert a not in hits
                    hits.add(a)
                    if n == 6 or not control:
                        certificate(n,a,exclude)
                    if not control:
                        return False
                    solver.add_clause([-v if val(v) else v for v in P[1:]])
            cells += 1
    if control:
        assert hits == brute(n,exclude), (n,exclude,hits,brute(n,exclude))
        if n == 6 and not exclude:
            assert 14 in hits
    print("EXHAUSTED", dict(n=n, exclude=exclude, cells=cells,
          rank_pairs_before_filter=2*((1 << (n-3))-1),
          hits=sorted(hits), elapsed=round(monotonic()-start,2)), flush=True)
    return True

print("solver", engine, flush=True)
for n in (6,7,8,9,10):
    for exclude in (False,True):
        assert search(n,exclude,True)
for n in (39,40,47,53,59):
    if not search(n,True):
        break
```
