```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import factorial, gcd, isqrt, prod
from fractions import Fraction
from random import Random
from threading import Timer
from time import monotonic
from pysat.solvers import Solver

# Search H on m peripheral bits. The gate is z*(1-2H(y)), where y_i
# records whether x_i differs from z. No singleton repair is required
# in this parametrization: H includes its constant and linear terms.
start = monotonic()
deadline = start + 278

@lru_cache(None)
def alphabet(r, group):
    if group == 'S':
        chart = [(1 << a.bit_count()) - 1 for a in range(1 << r)]
    else:
        if group == 'F':
            assert r == 7
            perms = []
            for a, b, c in permutations(range(1, 8), 3):
                if a ^ b == c:
                    continue
                perms.append(tuple(((a if i & 1 else 0) ^
                                    (b if i & 2 else 0) ^
                                    (c if i & 4 else 0)) - 1 for i in range(1, 8)))
        else:
            perms = [tuple((e*i+j) % r for i in range(r))
                     for e in ([1] if group == 'C' else [1, -1])
                     for j in range(r)]
        chart = [min(sum(1 << p[i] for i in range(r) if a >> i & 1)
                     for p in perms) for a in range(1 << r)]
    return tuple(chart), Counter(chart)

def necklace(w, dihedral):
    return {v[i:]+v[:i] for v in ([w, w[::-1]] if dihedral else [w])
            for i in range(len(w))}

def block_chart(r, group, t, outer):
    chart, size = alphabet(r, group)
    kinds = sorted(size)
    if outer == 'S':
        reps = combinations_with_replacement(kinds, t)
        def fix(w):
            return tuple(sorted(w))
        def orbit(w):
            return factorial(t) // prod(factorial(v) for v in Counter(w).values())
    else:
        @lru_cache(None)
        def fix(w):
            return min(necklace(w, outer == 'D'))
        reps = (w for w in product(kinds, repeat=t) if fix(w) == w)
        def orbit(w):
            return len(necklace(w, outer == 'D'))
    mask = (1 << r)-1
    def pack(w):
        return sum(x << (i*r) for i, x in enumerate(w))
    def canonical(x):
        return pack(fix(tuple(chart[(x >> (i*r)) & mask] for i in range(t))))
    return r*t, canonical, [(pack(w), orbit(w)*prod(size[x] for x in w)) for w in reps]

class Circuit:
    def __init__(self, solver, count, until):
        self.s = solver
        self.n = count+1
        self.until = until
        self.cache = {}
        self.s.add_clause([1])
    def choose(self, x, a, b):
        if x < 0:
            return self.choose(-x, b, a)
        if x == 1 or a == b:
            return a
        if (a, b) == (1, -1):
            return x
        if (a, b) == (-1, 1):
            return -x
        key = (x, a, b)
        y = self.cache.get(key)
        if y is not None:
            return y
        self.n += 1
        y = self.n
        if y % 2048 == 0 and (monotonic() > self.until or y > 200000):
            raise TimeoutError
        self.cache[key] = y
        for clause in ((-x, -a, y), (-x, a, -y), (x, -b, y), (x, b, -y)):
            if 1 not in clause:
                self.s.add_clause([k for k in clause if k != -1])
        return y

    def equality(self, row):
        terms = [(abs(c), x if c > 0 else -x) for x, c in row if c]
        if not terms:
            return
        terms.sort(reverse=True)
        rhs = sum(a for a, x in terms if x < 0)
        # Attainable suffix sums prune the exact BDD for this face equation.
        possible = [1] * (len(terms)+1)
        for i in reversed(range(len(terms))):
            p = possible[i+1]
            possible[i] = p | (p << terms[i][0])
        @lru_cache(None)
        def node(i, rem):
            if rem < 0 or not ((possible[i] >> rem) & 1):
                return -1
            if i == len(terms):
                return 1
            a, x = terms[i]
            return self.choose(x, node(i+1, rem-a), node(i+1, rem))
        self.s.add_clause([node(0, rhs)])
        node.cache_clear()

    def adder(self, terms):
        cols = defaultdict(list)
        for a, x in terms:
            while a:
                low = a & -a
                cols[low.bit_length()-1].append(x)
                a -= low
        digits = []
        j = 0
        while j <= max(cols, default=-1):
            col = cols[j]
            while len(col) > 1:
                a, b = col.pop(), col.pop()
                c = col.pop() if col else -1
                u = self.choose(a, -b, b)
                col.append(self.choose(u, -c, c))
                carry = self.choose(u, c, a)
                if carry != -1:
                    cols[j+1].append(carry)
            digits.append(col[0] if col else -1)
            j += 1
        return digits

    def ge(self, digits, target):
        if target <= 0:
            return 1
        if target >= 1 << len(digits):
            return -1
        q = 1
        for j, x in enumerate(digits):
            q = self.choose(x, q, -1) if target >> j & 1 else self.choose(x, 1, q)
        return q

def search(spec, d, seconds):
    end = min(monotonic()+seconds, deadline)
    groups = [block_chart(*s) for s in spec]
    m = sum(q[0] for q in groups)
    shifts = []
    off = 0
    for length, canon, _ in groups:
        shifts.append((off, (1 << length)-1, canon))
        off += length

    @lru_cache(65536)
    def canonical(x):
        return sum(canon((x >> sh) & mask) << sh for sh, mask, canon in shifts)

    points = {}
    for w in product(*(g[2] for g in groups)):
        rep = sum(a << sh for (a, _), (sh, _, _) in zip(w, shifts))
        points[rep] = prod(sz for _, sz in w)
    reps = sorted(points, key=lambda a: (a.bit_count(), a))
    assert sum(points.values()) == 1 << m
    ids = {x: 2+i for i, x in enumerate(reps)}
    weights = [2*points[x]*(2*x.bit_count()-m-1) for x in reps]
    denom = 1 << m
    label = (m+1, d, spec, len(reps))
    rng = Random(23)
    faces = []

    with Solver(name='g4') as sat:
        c = Circuit(sat, len(reps), end)
        for v in reps:
            if monotonic() >= end:
                raise TimeoutError
            bits = [1 << i for i in range(m) if (v >> i) & 1]
            if len(bits) <= d:
                continue
            # One (d+1)-face per high orbit is already exact. At the top v
            # its alternating sum contains the Möbius coefficient at v with
            # coefficient 1; all other coefficients in it are proper
            # submasks of degree >= d+1. Induct on the weight of v.
            mask = sum(bits[:d+1])
            checks = {mask}
            if len(reps) <= 165 and d == 7:
                checks.add(sum(rng.sample(bits, d+1)))
            for mask in checks:
                acc = Counter()
                sub = mask
                while True:
                    acc[ids[canonical(v ^ sub)]] += (-1)**sub.bit_count()
                    if not sub:
                        break
                    sub = (sub-1) & mask
                row = [(x, k) for x, k in acc.items() if k]
                faces.append(row)
                c.equality(row)

        terms = [(abs(k), ids[x] if k > 0 else -ids[x])
                 for x, k in zip(reps, weights) if k]
        base = denom - sum(k for k, x in terms if x < 0)
        unit = gcd(*(a for a, _ in terms))
        digits = c.adder([(a//unit, x) for a, x in terms])
        sat.set_phases([x for _, x in terms])
        known = denom  # H=0
        upper = base + sum(a for a, _ in terms)
        strict = isqrt(d << (2*m)) + 1
        target = strict
        strict_status = 'untried'
        best_bits = None
        while known < upper and monotonic()+0.1 < end:
            target_units = (target-base+unit-1)//unit
            bound = c.ge(digits, target_units)
            timer = Timer(max(0.01, end-monotonic()), sat.interrupt)
            timer.start()
            try:
                ans = sat.solve_limited(assumptions=[bound], expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                sat.clear_interrupt()
            if target == strict:
                strict_status = {True:'SAT', False:'UNSAT', None:'timeout'}[ans]
            if ans is None:
                break
            if ans:
                pos = {k for k in sat.get_model() if k > 0}
                assert all(sum(a for x, a in row if x in pos) == 0 for row in faces)
                known = denom + sum(w for x, w in zip(reps, weights) if ids[x] in pos)
                assert known >= target
                best_bits = sum(1 << j for j, x in enumerate(reps) if ids[x] in pos)
                if known >= strict:
                    # Output the signed opposite-pin dictionary for raw z s c.
                    # Each listed representative denotes its entire orbit.
                    dictionary = []
                    for v in reps:
                        if v.bit_count() > d:
                            break
                        coeff, sub = 0, v
                        while True:
                            if ids[canonical(sub)] in pos:
                                coeff += (-1)**(v.bit_count()-sub.bit_count())
                            if not sub:
                                break
                            sub = (sub-1) & v
                        if coeff:
                            dictionary.append((hex(v), coeff))
                    print('STRICT WITNESS', label, Fraction(known, denom),
                          dictionary, flush=True)
                    return True
            else:
                upper = base + (target_units-1)*unit
            if upper > known:
                target = base + (((known-base)//unit + (upper-base)//unit + 1)//2)*unit
        print(label, 'strict:', strict_status, 'L interval:',
              (str(Fraction(known, denom)), str(Fraction(upper, denom))),
              'best orbit table:', hex(best_bits) if best_bits is not None else 'constant',
              flush=True)
    return False

# The local symmetries include polygons and the Fano plane. In particular
# pentagonal blocks need not be invariant under all five-coordinate permutations.
def G(r, sym, t=1, outer='S'):
    return (r, sym, t, outer)

cases = [
    (7,[G(5,'D',3)]), (7,[G(4,'C',4)]), (7,[G(3,'S',6)]),
    (7,[G(7,'F',2),G(1,'S')]), (7,[G(6,'D',3)]),
    (7,[G(4,'C',3),G(3,'C')]), (7,[G(5,'D',4)]),
    (7,[G(5,'D',3,'C')]), (7,[G(3,'S',5,'D')]),
    (7,[G(7,'F',3)]), (9,[G(5,'D',4)]), (9,[G(7,'F',3)]),
    (7,[G(2,'S',9)]), (7,[G(4,'C',5)]), (7,[G(5,'D',3),G(1,'S')]),
    (7,[G(4,'C',4,'D')]), (7,[G(7,'F',2),G(3,'C')]),
    (9,[G(6,'D',4)]), (7,[G(3,'S',7)]), (7,[G(5,'D',2),G(7,'F')]),
    (7,[G(7,'D',2),G(2,'S')]), (9,[G(4,'C',5)]),
    (7,[G(3,'S',5,'C')]), (9,[G(5,'D',5)]),
    (7,[G(4,'C',3,'C'),G(4,'C')]), (9,[G(3,'S',8)]),
]
for j, (d, spec) in enumerate(cases):
    remaining = deadline-monotonic()
    if remaining < 1:
        break
    try:
        if search(spec, d, min(25, remaining/max(1,len(cases)-j))):
            break
    except TimeoutError:
        print((d,spec), 'encoding budget reached; not an exclusion', flush=True)
```
