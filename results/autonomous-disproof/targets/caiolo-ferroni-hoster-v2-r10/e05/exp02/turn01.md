```python
from itertools import combinations
from math import comb
import numpy as np
import sympy as sp

x = sp.symbols("x")
inf, v = 5, 6
edges = list(combinations(range(7), 2))
Dedges = list(combinations((0, 1, 2, inf), 2))
old = [tuple(sorted(t)) for i in range(5) for t in
       [(inf, i, (i+1) % 5), (i, (i+1) % 5, (i+3) % 5)]]
triangles = old + [(a, b, v) for a, b in Dedges]
B = np.zeros((16, len(edges)), dtype=np.int16)
for j, (a, b, c) in enumerate(triangles):
    for e, sign in [((b, c), 1), ((a, c), -1), ((a, b), 1)]:
        B[j, edges.index(e)] = sign

def subset_ranks(cols, p):
    cols = cols % p
    n = len(cols)
    ranks = np.empty(1 << n, dtype=np.int16)
    def visit(start, mask, basis):
        ranks[mask] = len(basis)
        for j in range(start, n):
            w = cols[j].copy()
            for pivot, row in basis:
                a = int(w[pivot])
                if a:
                    w = (w - a*row) % p
            nz = np.flatnonzero(w)
            newbasis = basis
            if len(nz):
                i = int(nz[0])
                row = (w * pow(int(w[i]), -1, p)) % p
                newbasis = basis + ((i, row),)
            visit(j+1, mask | (1 << j), newbasis)
    visit(0, 0, ())
    return ranks

def zeta(a):
    n = a.shape[0].bit_length() - 1
    for j in range(n):
        b = a.reshape(-1, 2, 1 << j, *a.shape[1:])
        b[:, 1] += b[:, 0]

def flat_layers(rk):
    masks = np.arange(len(rk))
    flat = np.ones(len(rk), dtype=bool)
    for i in range(len(rk).bit_length()-1):
        bit = 1 << i
        flat &= ((masks & bit) != 0) | (rk[masks | bit] > rk)
    return [masks[flat & (rk == k)] for k in range(int(rk[-1])+1)]

def chow(rk, layers):
    r = len(layers)-1
    F = [np.zeros((len(L), k+1), dtype=object) for k, L in enumerate(layers)]
    F[0][0, 0] = 1
    H = np.zeros(r+1, dtype=object)
    for k, L in enumerate(layers):
        gap = r-k
        H[gap:] += (-1)**gap * F[k].sum(axis=0)
        if k == r:
            break
        a = np.zeros((len(rk), k+1), dtype=object)
        a[L] = F[k]
        zeta(a)
        for j in range(k+1, r+1):
            gap = j-k
            term = a[layers[j]]
            if gap % 2 == 0:
                term = -term
            for b in range(gap+1):
                F[j][:, b:b+k+1] += term
    assert H[-1] == 0
    h = tuple(map(int, H[:-1]))
    assert h == h[::-1]
    return h

def definition_inverse(rk, layers):
    # For flats S <= T, chi^rev_ST(Q) is the sum over S <= A <= T
    # of (-1)^|A\S| Q^(r(A)-r(S)), grouping subsets by their closure.
    n, r = len(rk).bit_length()-1, len(layers)-1
    # A reduced-kernel entry has coefficient 1-norm <= gap * 2^|T\S|.
    # Along a chain the product is bounded by 2^(n+r), and there are
    # at most sum_{m=1}^r m^n <= r^(n+1) chains. Balanced digits are exact.
    bound = (1 << (n+r)) * r**(n+1)
    Q = 2*bound+1
    parity = np.array([(-1)**s.bit_count() for s in range(len(rk))], dtype=object)
    pending = np.zeros(len(rk), dtype=object)
    for k, L in enumerate(layers):
        if k == 0:
            h = np.array([1], dtype=object)
        else:
            numerator = (-1)**k * pending[L]
            h = numerator // (Q-1)
            assert np.all(h*(Q-1) == numerator)
        if k == r:
            value = int(h[0])
            break
        a = np.zeros(len(rk), dtype=object)
        a[L] = (-1)**k * parity[L] * h
        zeta(a)
        powers = np.array([Q**(j-k) if j >= k else 0 for j in range(r+1)],
                          dtype=object)
        a *= parity
        a *= powers[rk]
        zeta(a)
        pending += a
    coeff = []
    for _ in range(r):
        digit = (value+bound) % Q - bound
        coeff.append(digit)
        value = (value-digit)//Q
    assert value == 0
    return tuple(coeff)

def gamma(h):
    d = len(h)-1
    residual = list(h)
    g = []
    for j in range(d//2+1):
        c = residual[j]
        g.append(c)
        for i in range(d-2*j+1):
            residual[i+j] -= c*comb(d-2*j, i)
    assert not any(residual)
    while g and g[-1] == 0:
        g.pop()
    return tuple(g)

def sturm(coeff):
    P = sp.Poly.from_list(coeff[::-1], x, domain=sp.QQ)
    R = P.exquo(P.gcd(P.diff()))
    chain = R.sturm()
    def variations(values):
        signs = [1 if a > 0 else -1 for a in values if a != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (P.degree(), R.degree(),
            variations([(-1)**q.degree()*q.LC() for q in chain]),
            variations([q.eval(0) for q in chain]),
            variations([q.LC() for q in chain]))

groups = {}
print("Sturm tuples: (degree, square-free degree, V(-inf), V(0), V(+inf))")
for p in (2, 3):
    full = subset_ranks(B, p)
    oldmask = (1 << 10)-1
    assert int(full[oldmask]) == (9 if p == 2 else 10)
    assert all(full[oldmask ^ (1 << j)] == 9 for j in range(10))
    for f in range(64):
        removed = {Dedges[j] for j in range(6) if f & (1 << j)}
        keep = [i for i, e in enumerate(edges) if v not in e and e not in removed]
        oracle = f.bit_count() + subset_ranks(B[:10, keep], p)
        assert np.array_equal(full[f << 10:(f+1) << 10], oracle)
    for omit in [None, *range(6)]:
        if omit is None:
            rk, label = full, "none"
        else:
            i = 10+omit
            low = (1 << i)-1
            s = np.arange(1 << 15)
            rk = full[(s & low) | ((s & ~low) << 1)]
            label = "-".join("inf" if a == inf else str(a) for a in Dedges[omit])
        layers = flat_layers(rk)
        r, oldrank = len(layers)-1, int(rk[oldmask])
        assert oldmask in layers[oldrank]
        h = chow(rk, layers)
        assert h == definition_inverse(rk, layers)
        g = gamma(h)
        sg, sh = sturm(g), sturm(h)
        key = (p, r, r-oldrank, sum(map(len, layers)), g, h, sg, sh)
        groups.setdefault(key, []).append(label)
        print("checked", p, label, "rank", r, "H* Sturm", sh, flush=True)

for (p, r, corank, nf, g, h, sg, sh), labels in groups.items():
    print("field", p, "omitted", labels, "rank", r, "old-flat corank", corank,
          "flats", nf, "\n G ascending", g, "\n H* ascending", h,
          "\n Sturm G", sg, "Sturm H*", sh, flush=True)
```
