```python
from math import gcd
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22
import numpy as np

# Refine the same witness search to predecessors with two mismatches against
# some nonidentity rotation: the smallest positive rotational Hamming distance.
class CNF:
    def __init__(self):
        self.nv, self.cl, self.cache = 1, [[1]], {}

    def new(self):
        self.nv += 1
        return self.nv

    def gate(self, key, clauses):
        if key not in self.cache:
            z = self.new()
            self.cl.extend(clauses(z))
            self.cache[key] = z
        return self.cache[key]

    def xor(self, a, b):
        if a < 0: return -self.xor(-a, b)
        if b < 0: return -self.xor(a, -b)
        if a == b: return -1
        if a == 1: return -b
        if b == 1: return -a
        a, b = sorted((a, b))
        return self.gate(('x', a, b), lambda z: [
            [-a,-b,-z], [a,b,-z], [a,-b,z], [-a,b,z]])

    def both(self, a, b):
        if a == -1 or b == -1 or a == -b: return -1
        if a == 1 or a == b: return b
        if b == 1: return a
        a, b = sorted((a, b))
        return self.gate(('a', a, b), lambda z: [[-z,a], [-z,b], [z,-a,-b]])

    def mux(self, s, t, f):
        if s < 0: return self.mux(-s, f, t)
        if s == 1 or t == f: return t
        if t == 1: return -self.both(-s, -f)
        if f == 1: return -self.both(s, -t)
        if t == -1: return self.both(-s, f)
        if f == -1: return self.both(s, t)
        if t == -f: return self.xor(s, f)
        return self.gate(('m', s, t, f), lambda z: [
            [-s,-t,z], [-s,t,-z], [s,-f,z], [s,f,-z]])

def shift(z, k):
    return z[k:] + z[:k]

def rk(z):
    r = 0
    while z:
        r ^= z
        z >>= 1
    return r

def rots(z, n):
    return [((z << k) & ((1 << n)-1)) | (z >> (n-k)) for k in range(n)]

def minimum(z, n):
    return min(map(rk, rots(z, n)))

def gray(r):
    return r ^ (r >> 1)

def C(n, t):
    if t <= 0: return (1 << n)-2
    if t >= 1 << n: return 0
    z = f'{gray(t):0{n}b}'
    forbidden = [z[:j] + str(1-int(z[j])) for j, b in enumerate(f'{t:0{n}b}') if b == '1']
    M = np.zeros((n, n), dtype=object)
    for i in range(n):
        for b in '01':
            s = z[:i] + b
            if not any(s.endswith(f) for f in forbidden):
                j = next(j for j in reversed(range(n)) if s.endswith(z[:j]))
                M[i,j] += 1
    return int(np.trace(np.linalg.matrix_power(M, n))) - int(rk((1 << n)-1) >= t)

def certificate(n, u, v, primitive):
    x = gray(u)
    neighbors = [minimum(x ^ (1 << i), n) for i in range(n)]
    assert minimum(x,n) == u and minimum(gray(v),n) == v
    assert u < v and not any(u < a <= v for a in neighbors)
    period = len(set(rots(x,n)))
    assert not primitive or period == n
    count, lo, hi = C(n,u+1), u+1, v
    assert C(n,v+1) < count
    while lo < hi:
        m = (lo+hi)//2
        if C(n,m+1) < count: hi = m
        else: lo = m+1
    w, y = lo, gray(lo)
    distance = min((x ^ a).bit_count() for a in rots(y,n))
    assert minimum(y,n) == w and C(n,w) == count > C(n,w+1) and distance > 1
    print('CERT', dict(n=n, u=u, v=v, w=w, x=f'{x:0{n}b}', successor=f'{y:0{n}b}',
          period=period, minima=(minimum(x,n),minimum(y,n)), C_u1=count, C_w=C(n,w),
          C_w1=C(n,w+1), distance=distance, neighbor_minima_LSB_first=neighbors), flush=True)

def build(n, primitive):
    c = CNF()
    def word(): return [-1] + [c.new() for _ in range(n-2)] + [1]
    def parity(z):
        p, a = -1, []
        for b in z:
            p = c.xor(p, b)
            a.append(p)
        return a
    x, y = word(), word()
    u, v = parity(x), parity(y)

    # At the first unequal *word* bit j the rotated rank is smaller iff
    # the bound's prefix parity there is 1. No rotated rank variables needed.
    def row(z, bound, rankbits, tie):
        eq = [-c.xor(a,b) for a,b in zip(z,bound)]
        tail = [tie] * (n+1)
        for j in reversed(range(n)):
            tail[j] = c.mux(eq[j], tail[j+1], rankbits[j])
        return eq, tail

    for k in range(1,n):
        c.cl.append([-row(shift(x,k), x, u, 1 if primitive else -1)[1][0]])
        c.cl.append([-row(shift(y,k), y, v, -1)[1][0]])
    c.cl.append([-row(y, x, u, 1)[1][0]])  # not y <= x

    early = [c.new() for _ in x]
    low = [[] for _ in x]
    for k in range(n):
        eq, tail = row(shift(x,k), x, u, 1)
        prefix = 1
        for j in range(n):
            flip = c.mux(eq[j], u[j], tail[j+1])
            low[(k+j)%n].append(c.both(prefix, flip))
            prefix = c.both(prefix,eq[j])
    for e, choices in zip(early,low):
        c.cl.append([-e] + choices)

    # Add the upper-bound comparisons rotation by rotation. UNSAT of any
    # relaxation is conclusive; accept SAT only after checking every rotation.
    def upper(k):
        eq, tail = row(shift(x,k), y, v, 1)
        prefix = 1
        for j in range(n):
            flip = c.mux(eq[j], v[j], tail[j+1])
            at_most_v = c.mux(prefix, flip, tail[0])
            c.cl.append([early[(k+j)%n], -at_most_v])
            prefix = c.both(prefix,eq[j])
    upper(0)

    groups = {}
    if primitive and n > 9:
        for k in range(1,n//2+1):
            d = gcd(k,n)
            sel = c.new()
            dif = [c.xor(a,b) for a,b in zip(x,shift(x,k))]
            if 2*k == n:
                dif, bound = dif[:k], 1  # each mismatch pair is counted twice
            else:
                bound = 2
            enc = CardEnc.atmost(lits=dif, bound=bound, top_id=c.nv,
                                 encoding=EncType.seqcounter)
            c.nv = max(c.nv, enc.nv)
            c.cl.extend([-sel]+cl for cl in enc.clauses)
            groups.setdefault(d,[]).append((k,sel))
    jobs = []
    for d, ks in sorted(groups.items()):
        group = c.new()
        c.cl.append([-group] + [sel for _,sel in ks])
        jobs.append((d, [k for k,_ in ks], [group]))
    return c, x, u, v, upper, jobs

def pins(a, val):
    return [b if val >> i & 1 else -b for i,b in enumerate(reversed(a))]

def run(n, primitive):
    c,x,u,v,upper,jobs = build(n,primitive)
    installed = {0}
    with Minisat22(bootstrap_with=c.cl) as solver:
        def search(assumptions, seconds):
            deadline = monotonic()+seconds
            while monotonic() < deadline:
                timer = Timer(max(0.001,deadline-monotonic()), solver.interrupt)
                timer.start()
                try:
                    ans = solver.solve_limited(assumptions=assumptions, expect_interrupt=True)
                finally:
                    timer.cancel()
                    timer.join()
                    solver.clear_interrupt()
                if ans is not True: return ans
                model = set(solver.get_model())
                val = lambda a: int(''.join('1' if b in model else '0' for b in a),2)
                U,V,X = val(u),val(v),val(x)
                assert X == gray(U) and minimum(X,n) == U < V == minimum(gray(V),n)
                bad = set()
                for i in range(n):
                    ranks = list(map(rk,rots(X ^ (1 << i),n)))
                    if U < min(ranks) <= V:
                        bad.update(k for k,t in enumerate(ranks) if t <= V)
                if not bad:
                    certificate(n,U,V,primitive)
                    return True
                assert bad.isdisjoint(installed)
                old = len(c.cl)
                for k in sorted(bad): upper(k)
                solver.append_formula(c.cl[old:])
                installed.update(bad)
            return None

        if n == 9:
            a = search(pins(u,113)+pins(v,146), 5)
            assert a is (not primitive)
            if primitive: assert search([],5) is False
            print('CONTROL',n,primitive,a,flush=True)
            return False

        for d,ks,assumptions in jobs:
            # For each fixed k there are (n/d-1)*2^(d-1) such necklaces:
            # one of the d shift-cycles has two transitions, the others are
            # constant. All are primitive (a repeated word would repeat an
            # even number of transitions at least twice).
            sec = 9 if d <= 4 else (13 if d <= 10 else 26)
            start = monotonic()
            ans = search(assumptions,sec)
            print('SLICE',n,'gcd',d,'shifts',ks,'necklaces_per_shift',
                  (n//d-1)*(1 << (d-1)),{True:'SAT',False:'UNSAT',None:'UNKNOWN'}[ans],
                  'seconds',round(monotonic()-start,2),'upper_rows',len(installed),flush=True)
            if ans is True: return True
    return False

run(9,False)
run(9,True)
for n in (38,39,40,41):
    if run(n,True): break
```
