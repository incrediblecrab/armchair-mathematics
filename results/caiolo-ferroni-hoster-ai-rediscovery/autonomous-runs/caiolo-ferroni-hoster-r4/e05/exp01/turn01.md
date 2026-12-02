```python
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, gcd
from fractions import Fraction
from time import monotonic
import numpy as np

def submasks(mask):
    s = mask
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & mask

@lru_cache(None)
def weights(k, p, a):
    # [y^h] (1+y)^k y^a (1+2y)^(p-a).
    w = [0] * (k + p + 1)
    for j in range(k + 1):
        for i in range(p - a + 1):
            w[j + i + a] += comb(k, j) * comb(p - a, i) * 2**i
    return tuple((h, v) for h, v in enumerate(w) if v)

class PencilGraph:
    def __init__(self, edges):
        self.edges = edges
        n = len(edges)
        N = 1 << n
        self.all = N - 1
        self.cl, self.rk = [], []
        nv = 1 + max(max(e) for e in edges)
        for mask in range(N):
            labels = list(range(nv))
            for i, (u, v) in enumerate(edges):
                if mask >> i & 1:
                    a, b = labels[u], labels[v]
                    labels = [a if c == b else c for c in labels]
            self.rk.append(nv - len(set(labels)))
            self.cl.append(sum(1 << i for i,(u,v) in enumerate(edges)
                               if labels[u] == labels[v]))
        self.lower = {c: tuple(l for l in submasks(c) if l == self.cl[l])
                      for c in set(self.cl)}
        self.rank = self.rk[-1] + n
        self.perms = []
        for perm in permutations(range(nv)):
            im = [tuple(sorted((perm[u], perm[v]))) for u,v in edges]
            if all(e in edges for e in im):
                bits = [1 << edges.index(e) for e in im]
                self.perms.append(tuple(sum(b for i,b in enumerate(bits) if m >> i & 1)
                                        for m in range(N)))
        self.reps = [m for m in range(N) if min(q[m] for q in self.perms) == m]

        # Pack exact gamma vectors by evaluating at 2^96. Each gamma entry
        # on the {2,3} grid is <= number of maximal chains <= (4n)^rank.
        # Taking any mixed first difference costs at most another 2^n.
        assert N * (4*n)**self.rank < 2**95
        self.base = 1 << 96
        p = [1, 1]
        for d in range(2, self.rank + 1):
            p.append(p[-1] - self.base*p[-2])
        self.cf = [(-1)**(d+1)*p[d] for d in range(self.rank+1)]
        self.ch = [0] + [(-1)**(d+1)*p[d-1] for d in range(1,self.rank+1)]

        @lru_cache(None)
        def allowed(L, R, U, required):
            return tuple((q, q.bit_count()) for free in submasks(U & ~required)
                         if self.cl[R | (q := required | free)] == L)

        def sums(R, P, k, A):
            # Lower interval: retained axes R, whole pencils P, k coloops.
            # A extracts the coefficient of prod_{e in A}(m_e-2), with
            # all variables outside A specialized to 2.
            C = self.cl[R | P]
            r = self.rk[C] + P.bit_count() + k
            by_gap = [0] * (r+1)
            for L in self.lower[C]:
                U, RL, AL = P & L, R & L, A & L
                w = weights(k, (P & ~L).bit_count(), (A & ~L).bit_count())
                for Q, nq in allowed(L, RL, U, AL):
                    gap = r - self.rk[L] - nq
                    for h, mult in w:
                        if gap > h:
                            by_gap[gap-h] += mult * F(RL, Q, h, AL)
            return by_gap

        @lru_cache(None)
        def F(R, P, k, A):
            if not (R or P or k):
                return 1
            return sum(c*v for c,v in zip(self.cf, sums(R,P,k,A)))

        self.sums, self.F = sums, F

    def G(self, R, A):
        v = sum(c*z for c,z in zip(self.ch, self.sums(R,self.all,0,A)))
        coeff = []
        for _ in range((self.rank-1)//2+1):
            c = v % self.base
            if 2*c >= self.base:
                c -= self.base
            coeff.append(c)
            v = (v-c)//self.base
        assert v == 0
        return tuple(coeff)

    def table(self, reps):
        out = {}
        for R in reps:
            stab = [q for q in self.perms if q[R] == R]
            for A in range(self.all+1):
                if min(q[A] for q in stab) == A:
                    g = self.G(R,A)
                    for q in stab:
                        out[R,q[A]] = g
        return out

def scaled(g,z):
    a,b = z.numerator,z.denominator
    return sum(c*a**i*b**(len(g)-1-i) for i,c in enumerate(g))

def screen(table):
    polys = sorted(set(table.values()))
    print("entries, distinct, coefficient minima:",
          len(table),len(polys),tuple(map(min,zip(*polys))))
    rts = []
    for g in polys:
        roots = np.roots(g[::-1])
        if len(roots) != len(g)-1 or max(abs(z.imag) for z in roots)>1e-8:
            print("needs exact root count",g,roots)
            return
        rts.append(sorted(z.real for z in roots))
    bounds = [(min(a),max(a)) for a in zip(*rts)]
    print("diagnostic root ranges",bounds)
    sep = []
    for (_,left),(right,_) in zip(bounds,bounds[1:]):
        if not left<right:
            print("no common gap")
            return
        for b in range(1,10001):
            a = int(np.ceil(left*b))
            if left < a/b < right:
                sep.append(Fraction(a,b))
                break
        else:
            raise ArithmeticError("separator refinement needed")
    d = len(polys[0])-1
    columns = [[g[-1] for g in polys]]
    columns.extend([[(-1)**(d-1-i)*scaled(g,z) for g in polys]
                    for i,z in enumerate(sep)])
    columns.append([g[0] for g in polys])
    print("exact separators:",list(map(str,sep)))
    print("exact signed minima:",tuple(map(min,columns)))
    assert all(min(col)>0 for col in columns)

start=monotonic()
K=PencilGraph(list(combinations(range(4),2)))
KT=K.table(K.reps)
print("K4 edges, retained representatives",K.edges,K.reps)
print("all sizes 2; no axes, all axes:",KT[0,0],KT[K.all,0])
screen(KT)
m=(2,3,5,7,11,13)
R=21
from math import prod
rep=min(q[R] for q in K.perms)
q=next(q for q in K.perms if q[R]==rep)
unequal=tuple(sum(KT[rep,q[A]][i]*prod(m[j]-2 for j in range(6) if A>>j&1)
                  for A in range(64)) for i in range(5))
print("K4 unequal sample: retained mask, sizes, gamma:",R,m,unequal)
print("seconds K4",round(monotonic()-start,2),flush=True)

W=PencilGraph([(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(3,4),(1,4)])
print("wheel retained representatives",W.reps,flush=True)
start=monotonic()
WT=W.table([0,W.all])
print("wheel all sizes 2; no axes, all axes:",WT[0,0],WT[W.all,0])
screen(WT)
print("seconds wheel endpoint masks",round(monotonic()-start,2),W.F.cache_info())
```
