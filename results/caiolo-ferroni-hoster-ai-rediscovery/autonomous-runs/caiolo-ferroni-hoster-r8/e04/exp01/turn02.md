```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, sqrt
from fractions import Fraction
from time import monotonic
import gc
import numpy as np
import sympy as sp

start = monotonic()
O = (0, 1)
DEN = 10**12

def plus(a, b):
    return a[0] + b[0], a[1] * b[1]

def div(a, b):
    z, rem = divmod(a, b)
    assert not rem
    return z

class Model:
    def __init__(self, q, R):
        self.q = q
        hp = self.hp = [(q**k-1)//(q-1) for k in range(R+1)]
        eta = self.eta = 1 if q % 4 == 1 else -1
        hyp = (2, eta)
        sc = [(O, 1), ((1, 1), (q-1)//2), ((1, -1), (q-1)//2)]
        # For a fixed scalar b of a given class, count choices of a,c
        # by class of a and type of [[a,c],[c,b]].
        small = {}
        for b, _ in sc:
            z = Counter()
            for a, m in sc:
                if not a[0] or not b[0]:
                    z[a, a if a[0] else b] += m
                    z[a, hyp] += m*(q-1)
                else:
                    n0 = 1+a[1]*b[1]
                    nplus = (q-n0-eta)//2
                    z[a, a] += m*n0
                    z[a, (2, 1)] += m*nplus
                    z[a, (2, -1)] += m*(q-n0-nplus)
            small[b] = [(a, w, m) for (a, w), m in z.items() if m]
            assert sum(m for _, _, m in small[b]) == q*q

        # A mass is the number of Gram matrices in a fixed basis with
        # the indicated type and, if marked, fixed coordinate hyperplane.
        mass = {(O, None): 1}
        self.edge = [{}]
        for d in range(1, R+1):
            nxt = Counter()
            raw = defaultdict(Counter)
            for u, mu in mass.items():
                b, j = u
                if j is None:
                    n = b[0]
                    e = [(plus(b, a), q**n*m) for a, m in sc]
                    if n < d-1:
                        e.append((plus(b, hyp), q**(n+1)*(q**(d-1-n)-1)))
                    for w, count in e:
                        v = mu*count
                        nxt[w, None] += v
                        nxt[w, b] += v
                        raw[w, None][u] += hp[d]*v
                        raw[w, b][u] += v
                    continue

                # Distinct marked and child hyperplanes meet in J.
                # Remove the nondegenerate part of J by completing squares.
                n = j[0]
                h = d-2-n
                fac = mu*(hp[d]-1)*q**n
                def add(a, w, m):
                    if m:
                        raw[plus(j, w), plus(j, a)][u] += fac*m
                if b[0] < n+2:
                    scalar = (b[0]-n, b[1]*j[1])
                    for a, w, m in small[scalar]:
                        add(a, w, m)
                    add(hyp, plus(hyp, scalar), (q**h-1)*q*q)
                else:
                    assert b == plus(j, hyp) and h > 0
                    for a, m in sc:
                        add(a, plus(hyp, a), q*m)
                        add(hyp, plus(hyp, a), q*(q-1)*m)
                    add(hyp, plus(hyp, hyp), (q**h-q)*q*q)
            assert set(raw) == set(nxt)
            edge = {p: tuple((u, div(v, nxt[p])) for u, v in row.items())
                    for p, row in raw.items()}
            assert all(sum(m for u, m in row) == hp[d] for row in edge.values())
            assert sum(v for (w, k), v in nxt.items() if k is None) == q**(d*(d+1)//2)
            self.edge.append(edge)
            mass = nxt
        self.below = cache(self._below)
        self.npoints = cache(self._points)
        self.FH = cache(self._FH)

    def _below(self, d, p):
        if not d:
            return ()
        edge = self.edge[d][p]
        a = [defaultdict(int) for _ in range(d-1)]
        for u, m in edge:
            for j, sub in enumerate(self.below(d-1, u)):
                row = a[j]
                for v, n in sub:
                    row[v] += m*n
        return tuple(tuple((v, div(n, self.hp[d-j])) for v, n in row.items())
                     for j, row in enumerate(a)) + (edge,)

    def _points(self, d, p, mask):
        if d == 0:
            return 0
        if d == 1:
            w, k = p
            bit = 1 if not w[0] else 2 if w[1] == 1 else 4
            return int(bool(bit & mask)) if k is None else int(not w[0])
        return sum(m*self.npoints(1, v, mask) for v, m in self.below(d, p)[1])

    def _FH(self, d, p, mask):
        if not d:
            return (1,), (1,)
        n = self.npoints(d, p, mask)
        if any(self.npoints(d-1, v, mask) == n for v, m in self.edge[d][p]):
            return (), ()
        f, e = [0]*(d+1), [0]*(d+1)
        for j, row in enumerate(self.below(d, p)):
            a = [0]*(j+1)
            for u, m in row:
                g = self.FH(j, u, mask)[0]
                for i, t in enumerate(g):
                    a[i] += m*t
            k = d-j
            s = (-1)**k
            for i, t in enumerate(a):
                t *= s
                e[i+k] += t
                for l in range(i, i+k+1):
                    f[l] -= t
        h = tuple(i+j for i, j in zip(f, e))
        assert not h[-1] and h[:-1] == h[-2::-1] and h[0] > 0
        return tuple(f), h[:-1]

    def polynomial(self, r, sign, norm, mask):
        k = (r-1, sign*norm) if norm else (r-2, sign*self.eta)
        h = self.FH(r, ((r, sign), k), mask)[1]
        assert len(h) == r
        return h

def sign(h, a, den=DEN):
    lead, b = h[-1], 1
    for v in reversed(h[:-1]):
        b *= den
        lead = -a*lead + b*v
    return (lead > 0)-(lead < 0)

def sturm(h):
    x = sp.Symbol('x')
    p = sp.Poly.from_list(h[::-1], gens=x, domain=sp.ZZ)
    while p.eval(0) == 0:
        p = p.exquo(sp.Poly(x, x))
    s = p.sqf_part()
    chain = s.to_field().sturm()
    def var(seq):
        a = [v for v in seq if v]
        return sum(a != b for a,b in zip(a,a[1:]))
    return (s.degree(), var([int(sp.sign(f.LC()))*(-1)**f.degree() for f in chain]),
            var([int(sp.sign(f.eval(0))) for f in chain]))

def certify(h, q, want_gap):
    d = len(h)-1
    a, g = list(h), []
    for i in range(d//2+1):
        v = a[i]
        g.append(v)
        for j in range(d-2*i+1):
            a[i+j] -= v*comb(d-2*i,j)
    assert not any(a)
    # Scale reciprocal gamma roots by q before proposing separators.
    rr = np.roots([((-q)**i*v)/g[0] for i,v in enumerate(g)])
    if all(t.real > 0 and abs(t.imag) < 1e-8 for t in rr):
        roots = [1.] if d % 2 else []
        for y in rr.real/q:
            t = 1+y/2+sqrt(y*(1+y/4))
            roots.extend((t, 1/t))
        roots.sort()
        sep = [int((a+b)*DEN/2) for a,b in zip(roots,roots[1:])]
        if all(sign(h, v) == (-1)**i for i,v in enumerate(sep,1)):
            if not want_gap:
                return None, None
            for pad in (3, 100, 10000, 10**6):
                b = [(int(t*DEN)-pad, int(t*DEN)+pad+1) for t in roots]
                if (b[0][0] > 0 and all(v < w for (_,v),(w,_) in zip(b,b[1:]))
                    and all(sign(h,l)*sign(h,u) == -1 for l,u in b)):
                    return (min(Fraction(w,v) for (_,v),(w,_) in zip(b,b[1:])),
                            min(Fraction(z,u) for (u,_),(_,z) in zip(b,b[1:]))), None
            # Bisect on the exact integer grid if the proposals were imprecise.
            ends = [0]+sep+[max(int(2*DEN*roots[-1]), 2*DEN)]
            b = []
            for i, (l,u) in enumerate(zip(ends,ends[1:])):
                assert sign(h,l) == (-1)**i and sign(h,u) == -(-1)**i
                while u-l > 1:
                    v = (u+l)//2
                    s = sign(h,v)
                    if s == 0:
                        l = u = v
                        break
                    if s == (-1)**i:
                        l = v
                    else:
                        u = v
                b.append((l,u))
            return (min(Fraction(w,v) for (_,v),(w,_) in zip(b,b[1:])),
                    min(Fraction(z,u) for (u,_),(_,z) in zip(b,b[1:]))), None
    return None, sturm(h)

def enclose(lo, hi):
    n = 10**9
    return ((n*lo).__floor__(), (n*hi).__ceil__())

def batch(q, ranks):
    model = Model(q, max(ranks))
    total, distinct, hard = 0, 0, Counter()
    for r in ranks:
        unique, pert, ctrl = {}, [], []
        for eps, norm, mask in product((1,-1), (0,1,-1), range(8)):
            key = eps, norm, mask
            h = model.polynomial(r, *key)
            if h not in unique:
                unique[h] = certify(h, q, r == 14)
            gap, cert = unique[h]
            if cert is not None:
                hard[cert] += 1
                sf, vm, vz = cert
                if sf > vm-vz:
                    print("HIT r,q,det-character,norm-character,mask:", (r,q)+key,
                          "ascending H", h, "Sturm", cert, flush=True)
                    return False
                assert sf == r-1, ("multiple but no failed real-root test", q, r, key, cert)
            if gap:
                (ctrl if mask == 1 else pert).append((*gap,key))
            total += 1
        distinct += len(unique)
        if r == 14 and len(pert)+len(ctrl) == 48:
            def summarize(rows):
                best = min(rows, key=lambda a:a[1])
                return enclose(min(a[0] for a in rows),best[1]), best[2]
            print("rank 14 q", q, "min perturbed vs control ratio enclosures (units 1e-9), keys",
                  summarize(pert), summarize(ctrl), flush=True)
    print("q", q, "ranks", (min(ranks),max(ranks)), "cases", total,
          "distinct", distinct, "Sturm fallbacks", dict(hard),
          "elapsed", round(monotonic()-start,1), flush=True)
    return True

for q in (3,5,7,9,11,13,17,19,23,25,27,29,31,37,101,1009,65537):
    if monotonic()-start > 235:
        break
    if not batch(q, range(6,21)):
        break
    gc.collect()
```
