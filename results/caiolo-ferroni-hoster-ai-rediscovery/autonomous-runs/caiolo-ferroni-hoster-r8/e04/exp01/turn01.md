```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb, sqrt
from time import monotonic

import numpy as np
from scipy.sparse import csr_matrix
import sympy as sp

start = monotonic()
O = (0, 1)
DEN = 10**11

def orth(a, b):
    return a[0] + b[0], a[1] * b[1]

def exactdiv(a, b):
    v, rem = divmod(a, b)
    assert rem == 0, (a, b)
    return v

class Walk:
    def __init__(self, q, r):
        self.q = q
        squares = {i*i % q for i in range(1, q)}
        self.ch = [0] + [1 if i in squares else -1 for i in range(1, q)]
        self.nu = self.ch.index(-1)
        self.hp = hp = [(q**i-1)//(q-1) for i in range(r+1)]
        ch = self.ch
        hyp = (2, ch[-1])
        scalars = [(O, 1), ((1, 1), (q-1)//2), ((1, -1), (q-1)//2)]
        one = [O if not a else (1, ch[a]) for a in range(q)]

        # Residual two-dimensional Gram block when both radical covectors vanish.
        small = Counter()
        for a, b, c in product(range(q), repeat=3):
            det = (a*b-c*c) % q
            w = (2, ch[det]) if det else one[a or b]
            small[one[a], one[b], w] += 1

        forms = [{O: 1}]
        self.cover = [{}]
        for d in range(1, r+1):
            joint = Counter()
            for k, cnt in forms[-1].items():
                n, e = k
                h = d-1-n
                for a, mult in scalars:
                    joint[orth(k, a), k] += cnt*q**n*mult
                if h:
                    joint[orth(k, hyp), k] += cnt*q**(n+1)*(q**h-1)
            totals = Counter()
            for (w, k), cnt in joint.items():
                totals[w] += cnt
            assert sum(totals.values()) == q**(d*(d+1)//2)
            rows = defaultdict(dict)
            for (w, k), cnt in joint.items():
                rows[w, None][k, None] = exactdiv(hp[d]*cnt, totals[w])
                rows[w, k][k, None] = 1

            if d >= 2:
                pair = Counter()
                for j, cnt in forms[d-2].items():
                    n, e = j
                    h = d-2-n
                    base = cnt*q**(2*n)
                    def add(a, b, w, mult):
                        pair[(orth(j, w), orth(j, a)), (orth(j, b), j)] += base*mult
                    for (a, b, w), mult in small.items():
                        add(a, b, w, mult)
                    if h:
                        # Two covectors on rad(J): rank one. After splitting
                        # a hyperbolic plane, only the scalar on the kernel remains.
                        m = (q**h-1)*q*q
                        for a, mult in scalars:
                            w = orth(hyp, a)
                            add(hyp, a, w, m*mult)
                            add(a, hyp, w, m*mult)
                            add(hyp, hyp, w, m*(q-1)*mult)
                    if h >= 2:
                        add(hyp, hyp, orth(hyp, hyp),
                            (q**h-1)*(q**h-q)*q**3)
                for (p, u), cnt in pair.items():
                    rows[p][u] = exactdiv((hp[d]-1)*cnt, joint[p])
            assert all(sum(row.values()) == hp[d] for row in rows.values())
            forms.append(totals)
            self.cover.append({p: tuple(row.items()) for p, row in rows.items()})
        self.below = cache(self._below)
        self.points = cache(self._points)
        self.flat = cache(self._flat)
        self.solve = cache(self._solve)

    def _below(self, d, p):
        if not d:
            return ()
        edge = self.cover[d][p]
        rows = [defaultdict(int) for _ in range(d-1)]
        for t, m in edge:
            for j, row in enumerate(self.below(d-1, t)):
                for u, v in row:
                    rows[j][u] += m*v
        return tuple(tuple((u, exactdiv(v, self.hp[d-j])) for u, v in row.items())
                     for j, row in enumerate(rows)) + (edge,)

    def _points(self, d, p, mask):
        if not d:
            return 0
        if d == 1:
            (n, e), k = p
            bit = 1 if n == 0 else 2 if e == 1 else 4
            return int(bool(mask & bit)) if k is None else int(n == 0)
        return sum(m*self.points(1, t, mask) for t, m in self.below(d, p)[1])

    def _flat(self, d, p, mask):
        if not d:
            return True
        n = self.points(d, p, mask)
        return all(self.points(d-1, u, mask) < n for u, m in self.cover[d][p])

    def _solve(self, d, p, mask):
        if not d:
            return (1,), (1,)
        if not self.flat(d, p, mask):
            return (), ()
        # F=B^{-1}: first compute (FB)_{0,W}, then H*=(FD)_{0,W}.
        f, extra = [0]*(d+1), [0]*(d+1)
        for j, row in enumerate(self.below(d, p)):
            a = [0]*(j+1)
            for u, m in row:
                fu, _ = self.solve(j, u, mask)
                for i, v in enumerate(fu):
                    a[i] += m*v
            gap = d-j
            sign = (-1)**gap
            for i, v in enumerate(a):
                v *= sign
                extra[i+gap] += v
                for k in range(i, i+gap+1):
                    f[k] -= v
        h = tuple(i+j for i, j in zip(f, extra))
        assert h[-1] == 0 and h[:-1] == h[-2::-1] and h[0] > 0
        return tuple(f), h[:-1]

    def top(self, r, eps, normal):
        k = (r-1, eps*normal) if normal else (r-2, eps*self.ch[-1])
        return (r, eps), k

def bitset(v):
    return int.from_bytes(np.packbits(v, bitorder='little').tobytes(), 'little')

def direct_layout():
    r, q = 6, 3
    v = np.array([(0,)*i + (1,) + t for i in range(r)
                  for t in product(range(q), repeat=r-i-1)], dtype=np.int16)
    hyper = [bitset(row) for row in (v @ v.T) % q == 0]
    spaces, adj = [None]*(r+1), [None]*(r+1)
    spaces[r] = [(1 << len(v))-1]
    for k in range(r, 0, -1):
        ids, col = {}, []
        nchild = (q**k-1)//(q-1)
        for w in spaces[k]:
            children = {w & h for h in hyper}
            children.discard(w)
            assert len(children) == nchild
            col.extend(ids.setdefault(u, len(ids)) for u in children)
        spaces[k-1] = list(ids)
        adj[k] = csr_matrix((np.ones(len(col), dtype=np.int64),
                             np.array(col, dtype=np.int32),
                             np.arange(len(spaces[k])+1, dtype=np.int32)*nchild),
                            shape=(len(spaces[k]), len(ids)))
    print("direct ambient subspaces by rank:", tuple(map(len, spaces)), flush=True)
    return v, spaces, adj

def normal_vector(q, r, cls, ch):
    for t in product(range(q), repeat=3):
        if any(t) and ch[sum(a*a for a in t) % q] == cls:
            return t + (0,)*(r-3)
    raise ArithmeticError("normal unavailable")

def direct(layout, model, eps, cls, mask):
    v, spaces, adj = layout
    r, q = 6, 3
    diag = np.array([1]*5+[1 if eps == 1 else model.nu], dtype=np.int16)
    w = np.array(normal_vector(q, r, cls, model.ch), dtype=np.int16)
    values = ((v*v) @ diag) % q
    inside = (v @ (diag*w)) % q == 0
    bits = np.array([1, 2, 4], dtype=np.int8)[values]
    keep = bitset((~inside & (values == 0)) | (inside & ((bits & mask) != 0)))
    counts = [np.array([(s & keep).bit_count() for s in row]) for row in spaces]
    flags = [np.array([True])]
    prop = [np.ones((1, 1), dtype=np.int64)]
    for k in range(1, r+1):
        a = adj[k]
        kids = a.indices.reshape(len(spaces[k]), -1)
        flags.append(counts[k] > counts[k-1][kids].max(axis=1))
        f = np.zeros((len(spaces[k]), k+1), dtype=np.int64)
        extra = np.zeros_like(f)
        bound = 0
        for j in range(k):
            gap = k-j
            assert int(np.abs(prop[j]).max())*model.hp[k] < 2**62
            tmp = a @ prop[j]
            divisor = model.hp[gap]
            assert not (tmp % divisor).any()
            prop[j] = tmp // divisor
            bound += (gap+1)*int(np.abs(prop[j]).max())
            assert bound < 2**62
            signed = prop[j] if gap % 2 == 0 else -prop[j]
            for i in range(gap+1):
                f[:, i:i+j+1] -= signed
            if k == r:
                extra[:, gap:] += signed
        prop.append(f * flags[k][:, None])
    assert flags[-1][0]
    return (tuple(int(x.sum()) for x in flags),
            tuple(map(int, (f+extra)[0, :-1])))

def gamma(h):
    d = len(h)-1
    v, g = list(h), []
    for i in range(d//2+1):
        a = v[i]
        g.append(a)
        for j in range(d-2*i+1):
            v[i+j] -= a*comb(d-2*i, j)
    assert not any(v)
    return tuple(g)

def sign_at_magnitude(h, p, den):
    a, b = h[-1], 1
    for v in reversed(h[:-1]):
        b *= den
        a = -p*a+b*v
    return (a > 0)-(a < 0)

def sturm_certificate(h):
    x = sp.Symbol("x")
    p = sp.Poly.from_list(list(reversed(h)), gens=x, domain=sp.ZZ)
    while p.eval(0) == 0:
        p = p.exquo(sp.Poly(x, x))
    s = p.sqf_part()
    chain = s.to_field().sturm()
    def variations(signs):
        v = [a for a in signs if a]
        return sum(a != b for a, b in zip(v, v[1:]))
    left = variations([int(sp.sign(f.LC()))*(-1)**f.degree() for f in chain])
    right = variations([int(sp.sign(f.eval(0))) for f in chain])
    return s.degree(), left, right

@cache
def isolate(h):
    d = len(h)-1
    g = gamma(h)
    # Floating point only proposes endpoints. Integer opposite signs on d
    # disjoint intervals certify d simple strictly negative roots.
    ys = np.roots([(-1)**i*(v/g[0]) for i, v in enumerate(g)])
    if all(abs(y.imag) < 1e-9 and y.real > 0 for y in ys):
        roots = [1.] if d % 2 else []
        for y in ys.real:
            big = 1+y/2+sqrt(y*(1+y/4))
            roots.extend((1/big, big))
        for pad in (2, 50, 10000, 1000000):
            boxes = [(int(t*DEN)-pad, int(t*DEN)+pad+1) for t in sorted(roots)]
            if (len(boxes) == d and boxes[0][0] > 0
                    and all(b < c for (_, b), (c, _) in zip(boxes, boxes[1:]))
                    and all(sign_at_magnitude(h, a, DEN)*sign_at_magnitude(h, b, DEN) == -1
                            for a, b in boxes)):
                return boxes, None
    return None, sturm_certificate(h)

def ratio_interval(boxes):
    pairs = list(zip(boxes, boxes[1:]))
    return (min(Fraction(c, b) for (a, b), (c, d) in pairs),
            min(Fraction(d, a) for (a, b), (c, d) in pairs))

def outward(a, b):
    n = 10**9
    return f"[{(a*n).__floor__()}/{n},{(b*n).__ceil__()}/{n}]"

def run_group(model, r, layout=None):
    q = model.q
    polys, boxes_all, gaps, controls = set(), [], [], []
    fallbacks = Counter()
    direct_checks = 0
    for eps, cls, mask in product((1, -1), (0, 1, -1), range(8)):
        p = model.top(r, eps, cls)
        if p not in model.cover[r]:
            continue
        _, h = model.solve(r, p, mask)
        assert h and len(h) == r, (r, q, p, mask)
        delta = 1 if eps == 1 else model.nu
        key = (delta, cls, mask)
        if layout is not None:
            fh, dh = direct(layout, model, eps, cls, mask)
            orbit_fh = tuple(sum(m for u, m in row if model.flat(j, u, mask))
                             for j, row in enumerate(model.below(r, p))) + (1,)
            assert (fh, dh) == (orbit_fh, h), (key, fh, orbit_fh, dh, h)
            direct_checks += 1
            if cls == 0 and mask in (1, 2):
                print("small", key, "flat counts", fh, "H ascending", h, flush=True)
        polys.add(h)
        boxes, st = isolate(h)
        if st is not None:
            sf, vl, vr = st
            fallbacks[st] += 1
            if sf > vl-vr:
                print("HIT: r,q,delta,normal-class,mask", (r, q)+key,
                      "w", normal_vector(q, r, cls, model.ch),
                      "ascending H", h, "sqfree degree,V(-inf),V(0)", st, flush=True)
                return False
        else:
            boxes_all.append(boxes)
            lo, hi = ratio_interval(boxes)
            gaps.append((lo, hi, key))
            if mask == 1:
                controls.append((lo, hi, key))
    print("r,q", (r, q), "cases", len(boxes_all)+sum(fallbacks.values()),
          "distinct H", len(polys), "full-degree sign certificates", len(boxes_all),
          "Sturm fallbacks", dict(fallbacks), "direct comparisons", direct_checks, flush=True)
    if gaps and controls:
        best = min(gaps, key=lambda a: a[1])
        print("min adjacent magnitude ratio", outward(min(a[0] for a in gaps), best[1]),
              "attained to enclosure precision at (delta,normal,mask)", best[2],
              "control min", outward(min(a[0] for a in controls), min(a[1] for a in controls)),
              flush=True)
    if (r, q) == (14, 31) and len(boxes_all) == 48:
        sep = []
        for i in range(r-2):
            l = max(row[i][1] for row in boxes_all)
            u = min(row[i+1][0] for row in boxes_all)
            if l >= u:
                sep.append(None)
                continue
            for den in (1, 10, 100, 1000, 10000, 10**6, DEN):
                n = (l*den)//DEN + 1
                if n*DEN < u*den:
                    sep.append(str(Fraction(n, den)))
                    break
        print("common positive separators for H(-s), None if no common gap:", sep, flush=True)
    return True

layout = direct_layout()
ok = run_group(Walk(3, 6), 6, layout)
del layout
for q in (31, 29, 37):
    if not ok or monotonic()-start > 235:
        break
    model = Walk(q, 15)
    for r in (14, 13, 15):
        ok = run_group(model, r)
        if not ok or monotonic()-start > 235:
            break
print("elapsed seconds", round(monotonic()-start, 2), flush=True)
```
