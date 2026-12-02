```python
from itertools import product
from math import comb
from fractions import Fraction
import sympy as sp

n = sp.Symbol("n")

def diagram(mu, tail):
    lam = (9 + tail, 8, 6, 5, 3, 2, 1)
    inner = mu + (0,) * (len(lam) - len(mu))
    return [(i, j) for i, (a, b) in enumerate(zip(lam, inner), 1)
            for j in range(i + b, i + a)]

def ideals(cells):
    masks = [0]
    for h, (i, j) in enumerate(cells):
        need = sum(1 << g for g, (r, s) in enumerate(cells[:h])
                   if r == i or s == j)
        masks += [I | (1 << h) for I in masks if I & need == need]
    pred = [[u for u in range(v) if masks[u] & J == masks[u]]
            for v, J in enumerate(masks)]
    return masks, pred

def marked_counts(mu):
    cells = diagram(mu, 0)
    m = len(cells)
    masks, pred = ideals(cells)
    bit = 1 << cells.index((1, 9))
    present = [v for v, J in enumerate(masks) if J & bit]
    succ = [[] for _ in masks]
    for v in present:
        for u in pred[v]:
            if masks[u] & bit:
                succ[u].append(v)

    # suffix[q][v]: strict q-step chains from marked ideal v to the full ideal.
    suffix = [[0] * (len(masks) - 1) + [1]]
    for q in range(1, m):
        old = suffix[-1]
        suffix.append([sum(old[v] for v in vs) for vs in succ])

    before = [1] + [0] * (len(masks) - 1)
    c = {}
    for j in range(1, m + 1):
        step = [sum(before[u] for u in us) for us in pred]
        crossing = [(v, step[v]) for v in present if step[v]]
        for q in range(m - j + 1):
            count = sum(w * suffix[q][v] for v, w in crossing)
            if count:
                c[j + q, j] = count
        for v in present:
            step[v] = 0
        before = step
    assert c[1, 1] == 1
    return m, c

def check_two_cell_tail(mu, c):
    cells = diagram(mu, 2)
    masks, pred = ideals(cells)
    vec = [1] + [0] * (len(masks) - 1)
    linear = Fraction(0)
    for r in range(1, len(cells) + 1):
        vec = [sum(vec[u] for u in us) for us in pred]
        # Vandermonde expansion in binom(t,r); check every surjection count.
        predicted = sum(w * comb(2 + k - j, 2) * comb(2, r - k)
                        for (k, j), w in c.items() if 0 <= r - k <= 2)
        assert vec[-1] == predicted, (mu, r, vec[-1], predicted)
        linear += Fraction((-1)**(r - 1) * vec[-1], r)
    return linear

for mu in product((5, 6, 7), (3, 4), (1, 2)):
    m, c = marked_counts(mu)
    direct = check_two_cell_tail(mu, c)

    # Partial fractions L(n) = sum_a R[a]/(n+a). Each (k,j) term
    # has simple poles -a for k-j+1 <= a <= k.
    R = [0] * (m + 1)
    for (k, j), w in c.items():
        b = w * comb(k - 1, j - 1)
        for a in range(k - j + 1, k + 1):
            R[a] += (-1)**(a + j) * b * comb(j - 1, k - a)
    poles = [a for a in range(1, m + 1) if R[a]]
    assert sum(Fraction(R[a], a + 2) for a in poles) == direct
    if not poles:
        print(mu, "L identically zero", flush=True)
        continue

    H = sp.Poly(1, n)
    for a in poles:
        H *= sp.Poly(n + a, n)
    P = sum((R[a] * H.exquo(sp.Poly(n + a, n)) for a in poles),
            sp.Poly(0, n))
    # H divides D and D/H has only negative roots.
    roots = P.count_roots(2, sp.oo)
    candidates = {2}
    if roots:
        for (lo, hi), mult in P.intervals(inf=2, eps=sp.Rational(1, 4)):
            candidates.update(range(max(2, int(sp.floor(lo)) - 1),
                                    int(sp.ceiling(hi)) + 2))
    negative = next((h for h in sorted(candidates) if P.eval(h) < 0), None)
    print("mu", mu, "m", m, "L(2)", direct,
          "roots[2,infty)", roots, "leading asymptotic", (int(P.LC()), P.degree() - H.degree()),
          "nonzero residues (a,R_a)", [(a, R[a]) for a in poles], flush=True)
    if negative is not None:
        print("COUNTEREXAMPLE lambda", (9 + negative, 8, 6, 5, 3, 2, 1),
              "mu", mu, "n", negative, "L", P.eval(negative) / H.eval(negative),
              "nonzero (k,j,c)", sorted((k, j, w) for (k, j), w in c.items()), flush=True)
```
