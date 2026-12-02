```python
from collections import Counter
from itertools import product
from math import comb
import sympy as sp

x = sp.symbols("x")
def poly(coeffs):
    return sp.Poly.from_list(list(reversed(coeffs)), x, domain=sp.QQ)

one, X, zero = poly([1]), poly([0, 1]), poly([0])

def reduce_fraction(a, q):
    d = a.gcd(q)
    a, q = a.exquo(d), q.exquo(d)
    scale = 1 / q.nth(0)
    return a.mul_ground(scale), q.mul_ground(scale)

def step(states, cap, start_slot=False):
    out = {}
    for (a, b), coeffs in states.items():
        slots = a + b + int(start_slot)
        for j in range((cap if slots else 0) + 1):
            multiplicity = comb(slots + j - 1, j) if j else 1
            dst = out.setdefault((b, j), [])
            needed = len(coeffs) + j
            if len(dst) < needed:
                dst.extend([0] * (needed - len(dst)))
            for i, v in enumerate(coeffs):
                dst[i + j] += multiplicity * v
    return out

def cut_weights(states):
    assert set(states) <= {(0, 0), (1, 0)}
    return tuple(poly(states.get(key, [0])) for key in [(0, 0), (1, 0)])

def rotate(w, s):
    return w[s:] + w[:s]

def letters(w):
    return "".join("WB"[b] for b in w)

def necklaces(m):
    n = 2 * m
    seen = set()
    for u in product((0, 1), repeat=m):
        w = u + tuple(1 - b for b in u)
        rotations = {rotate(w, s) for s in range(n)}
        if len(rotations) != n or min(rotations) in seen:
            continue
        w = min(rotations)
        seen.add(w)
        if sum(w[i - 1] != w[i] for i in range(n)) <= 2:
            continue
        cut = next(i for i in range(n) if (w[i-2], w[i-1], w[i]) == (1, 1, 0))
        yield rotate(w, cut)  # index 0 is the W at the common BB|W cut

def continuation(w):
    n = len(w)
    st = {(1, 0): [1]}
    for h in range(1, n + 1):
        st = step(st, 1 - w[(h-1) % n] + w[h % n])
    E, T = cut_weights(st)
    assert T.nth(0) == 0
    return reduce_fraction(E, one - T)

def prefix(w, s):
    n = len(w)
    end = (-s) % n
    while end < 3:
        end += n
    st = {(0, 0): [1]}
    allowance = 2 - w[s-1]
    for h in range(end + 1):
        cap = w[s] if h == 0 else 1 - w[(s+h-1) % n] + w[(s+h) % n]
        st = step(st, cap, h <= allowance)
    return cut_weights(st)

hits = []
print("m | eligible | full-degree F | reducible Q | factors tested | "
      "factors visible in a tree | best #zero pairs among visible factors | hits")
for m in range(3, 9):
    c = Counter()
    best = -1
    best_example = None
    for w in necklaces(m):
        n = len(w)
        c["eligible"] += 1
        A, Q = continuation(w)
        assert Q.degree() <= n and A.gcd(Q).degree() == 0
        if Q.degree() != n:
            continue
        c["full"] += 1
        factors = Q.factor_list()[1]
        c["reducible"] += int(sum(k for _, k in factors) > 1)
        e, t = zip(*(prefix(w, s) for s in range(n)))
        for f, k in factors:
            f = f.mul_ground(1 / f.nth(0))
            if f == one - X:
                continue
            c["factors"] += 1
            residues = [v.rem(f) for v in t]
            visible = next((s for s, r in enumerate(residues) if not r.is_zero), None)
            if visible is None:
                continue
            c["visible"] += 1
            pairs = [(residues[s] + residues[s+m]).rem(f) for s in range(m)]
            zeros = [s for s, r in enumerate(pairs) if r.is_zero]
            if len(zeros) > best:
                best = len(zeros)
                best_example = (letters(w), f.as_expr(), zeros)
            if len(zeros) == m:
                c["hits"] += 1
                Hnum = (one-X) * (Q*sum(e, zero) + A*sum(t, zero))
                _, Hden = reduce_fraction(Hnum, Q)
                assert Hden.degree() < n
                hits.append((letters(w), A, Q, f, k, pairs, visible,
                             residues[visible], Hden))
    print(m, c["eligible"], c["full"], c["reducible"], c["factors"],
          c["visible"], f"{best}/{m}" if best >= 0 else "-", c["hits"], sep=" | ")
    if best_example is not None:
        print("  best witness (P, f, zero pair indices):", best_example)

print("TOTAL HITS:", len(hits))
for w, A, Q, f, k, pairs, s, r, Hden in hits:
    print("P =", w, " U =", w[:len(w)//2])
    print("A =", A.as_expr())
    print("Q =", Q.as_expr(), "=", sp.factor(Q.as_expr()))
    print("f =", f.as_expr(), " multiplicity in Q =", k)
    print("opposite pair residues =", [v.as_expr() for v in pairs])
    print("s =", s, " t_s mod f =", r.as_expr(), " A mod f =", A.rem(f).as_expr())
    print("reduced H denominator =", Hden.as_expr(), " degree =", Hden.degree())
```
