```python
from functools import cache
from itertools import combinations, permutations
from math import comb, prod
from fractions import Fraction
from time import monotonic

def subs(mask):
    while True:
        yield mask
        if not mask:
            return
        mask = (mask - 1) & original  # replaced below by the two-mask iterator

def subs(mask):
    s = mask
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & mask

class Graph:
    def __init__(self, edges):
        self.edges = edges
        n = len(edges)
        self.full = (1 << n) - 1
        nv = max(max(e) for e in edges) + 1
        self.cl, self.rk = [], []
        for mask in range(1 << n):
            c = list(range(nv))
            for i, (u, v) in enumerate(edges):
                if mask >> i & 1:
                    a, b = c[u], c[v]
                    c = [a if x == b else x for x in c]
            self.rk.append(nv - len(set(c)))
            self.cl.append(sum(1 << i for i,(u,v) in enumerate(edges) if c[u] == c[v]))
        self.lower = {C: [L for L in subs(C) if self.cl[L] == L] for C in set(self.cl)}
        self.rank = n + self.rk[-1]
        self.group = []
        for perm in permutations(range(nv)):
            im = [tuple(sorted((perm[u], perm[v]))) for u,v in edges]
            if all(e in edges for e in im):
                bits = [1 << edges.index(e) for e in im]
                self.group.append([sum(b for i,b in enumerate(bits) if m >> i & 1)
                                   for m in range(1 << n)])
        self.reps = [m for m in range(1 << n) if m == min(q[m] for q in self.group)]

    @cache
    def blocks(self, R, P):
        out = []
        for L in self.lower[self.cl[R | P]]:
            RL = R & L
            qs = [(Q, self.rk[L] + Q.bit_count()) for Q in subs(P & L)
                  if self.cl[RL | Q] == L]
            if qs:
                out.append((RL, P & ~L, qs))
        return out

    def evaluator(self, lo, hi):
        # A bit of B chooses hi rather than lo. Here B specifies actual
        # grid values; no parameter differences are used in this recurrence.
        n = len(self.edges)
        bound = (1 << n) * (n + sum(map(max, zip(lo, hi))))**self.rank
        base = 1 << (bound.bit_length() + 2)
        p = [1, 1]
        for j in range(2, self.rank + 1):
            p.append(p[-1] - base*p[-2])
        cf = [(-1)**(d+1)*p[d] for d in range(self.rank+1)]
        ch = [0] + [(-1)**(d+1)*p[d-1] for d in range(1,self.rank+1)]

        @cache
        def weight(k, M, B):
            w = [comb(k,h) for h in range(k+1)]
            for e in range(n):
                if M >> e & 1:
                    m = hi[e] if B >> e & 1 else lo[e]
                    w = [a + m*b for a,b in zip(w+[0], [0]+w)]
            return tuple(enumerate(w))

        def calc(R, P, k, B, factors):
            r = self.rk[R | P] + P.bit_count() + k
            by_gap = [0]*(r+1)
            for RL, M, qs in self.blocks(R,P):
                w = weight(k,M,B & M)
                for Q, lower_rank in qs:
                    gap = r - lower_rank
                    b = B & Q
                    for h, mult in w:
                        if h >= gap:
                            break
                        by_gap[gap-h] += mult*F(RL,Q,h,b)
            return sum(c*z for c,z in zip(factors,by_gap))

        @cache
        def F(R, P, k, B):
            return calc(R,P,k,B,cf) if R or P or k else 1

        def G(R,B):
            return calc(R,self.full,0,B,ch)

        def unpack(v):
            out = []
            for _ in range((self.rank-1)//2+1):
                c = v % base
                if c*2 >= base:
                    c -= base
                out.append(c)
                v = (v-c)//base
            assert v == 0
            return tuple(out)
        return G, unpack, F.cache_clear

def check(name, edges, seps, sampleR, sizes):
    start = monotonic()
    g = Graph(edges)
    n = len(edges)
    N = 1 << n
    G, unpack, clear = g.evaluator((2,)*n, (3,)*n)
    unique, table = set(), {}
    grid_orbits = 0
    for step, R in enumerate(g.reps,1):
        stab = [q for q in g.group if q[R] == R]
        vals = [None]*N
        for B in range(N):
            if vals[B] is None:
                v = G(R,B)
                grid_orbits += 1
                for q in stab:
                    vals[q[B]] = v
        # Exact multiaffine interpolation in the shifted sizes m_e-2.
        for j in range(n):
            for B in range(N):
                if B >> j & 1:
                    vals[B] -= vals[B ^ (1 << j)]
        row = tuple(map(unpack,vals))
        unique.update(row)
        table[R] = row
        clear()
        if step % 12 == 0:
            print(name, "retained orbits finished", step, "seconds",
                  round(monotonic()-start,1), flush=True)
    print(name, "retained orbits, grid orbits, interpolant entries, distinct:",
          len(g.reps),grid_orbits,len(table)*N,len(unique))
    print("base cases (all sizes 2), no axes / all axes:",table[0][0],table[N-1][0])
    d = (g.rank-1)//2
    def signs(v):
        return ((v[-1],) + tuple(
            (-1)**(d-1-j)*sum(c*z.numerator**i*z.denominator**(d-i)
                              for i,c in enumerate(v)) for j,z in enumerate(seps)
        ) + (v[0],))
    minima = tuple(map(min,zip(*(signs(v) for v in unique))))
    print("separators",list(map(str,seps)),"exact signed minima",minima)
    if min(minima) <= 0:
        print("first separator miss:",next(v for v in sorted(unique) if min(signs(v))<=0))
    print("gamma coefficient minima",tuple(map(min,zip(*unique))))
    rep = min(q[sampleR] for q in g.group)
    q = next(q for q in g.group if q[sampleR] == rep)
    sample = tuple(sum(table[rep][q[A]][i]*prod(sizes[j]-2 for j in range(n) if A>>j&1)
                       for A in range(N)) for i in range(d+1))
    direct, decode, _ = g.evaluator(sizes,sizes)
    assert sample == decode(direct(sampleR,0))
    print("finite unequal case, independently of interpolation:",sampleR,sizes,sample)
    print("seconds",round(monotonic()-start,2),flush=True)

check("K4",list(combinations(range(4),2)),
      [Fraction(-4),Fraction(-1,3),Fraction(-1,16)],21,(2,3,5,7,11,13))
check("wheel",[(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(3,4),(1,4)],
      [Fraction(-1),Fraction(-1,4),Fraction(-1,16),Fraction(-1,128)],
      85,(2,3,5,7,11,13,17,19))
```
