```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import isqrt
import networkx as nx
import sympy as sp

x = sp.Symbol("x")
X = sp.Poly(x, x, domain=sp.ZZ)
ONE = X**0
S = 2**96
EPS = sp.Rational(1, 16*S)
NS = (27, 31, 35, 39)

def encode(G, u, parent=None):
    return tuple(sorted(encode(G, v, u) for v in G[u] if v != parent))

def parents(h):
    out = []
    def visit(t, p):
        i = len(out)
        out.append(p)
        for child in t:
            visit(child, i)
    visit(h, -1)
    return out

@cache
def pd(h):
    P, D = X, ONE
    for child in h:
        A, B = pd(child)
        P, D = P*A - D*B, D*A
    return P, D

def compress(P):
    # P(x) = x^(deg(P) mod 2) times the returned polynomial at x^2.
    c = P.all_coeffs()
    assert not any(c[1::2])
    return sp.Poly.from_list(c[::2], x, domain=sp.ZZ)

@cache
def factor_roots(f):
    if f.degree() == 1:
        a = -f.TC()/f.LC()
        return ((a, a, f, 0),) if a > 4 else ()
    intervals = f.intervals(inf=4, eps=EPS)
    assert all(a > 4 and m == 1 for (a, b), m in intervals)
    return tuple((a, b, f, i) for i, ((a, b), m) in enumerate(intervals))

@cache
def roots_above_four(f):
    return tuple(sorted((r for g, _ in f.factor_list()[1]
                         for r in factor_roots(g)), key=lambda r: r[0]))

def sqrt_box(a, b):
    # Integer endpoints in units of 2^-96, rounded outwards.
    return isqrt(int(a*S*S)), isqrt(int(b*S*S)) + 1

@cache
def energy(h):
    P, D = pd(h)
    head_roots = roots_above_four(compress(P))
    rho2 = head_roots[-1] if head_roots else None
    F = compress(P*P - X*P*D + D*D)
    sign_test = compress(D*D - P*P)
    found = []
    for r in roots_above_four(F):
        a, b = r[:2]
        if rho2 is not None:
            if r == rho2 or b < rho2[0]:
                continue
            assert a > rho2[1]
        # Above rho, D>0 and P/D=x-tau(x) is positive and increasing.
        # Thus endpoint signs certify the decaying or growing solution.
        if sign_test.eval(b) > 0:
            found.append(r)
        else:
            assert sign_test.eval(a) < 0
    assert len(found) <= 1
    return found[0] if found else None

heads = []
orders = []
energies = []
bins = defaultdict(list)
boxes = {}
for n, expected in zip(range(5, 11), (9, 20, 48, 115, 286, 719)):
    all_h = {encode(G, u) for G in nx.nonisomorphic_trees(n) for u in G}
    assert len(all_h) == expected
    eligible = sorted(h for h in all_h if len(h) >= 2)
    start = len(heads)
    for h in eligible:
        r = energy(h)
        if r is None:
            continue
        a, b = r[:2]
        assert int(a) == int(b)
        boxes[r] = sqrt_box(a, b)
        bins[int(a)].append(len(heads))
        heads.append(h)
        orders.append(n)
        energies.append(r)
    print("heads: order, root-degree eligible, bound energy:",
          n, len(eligible), len(heads)-start, flush=True)

leaf = ()
end3 = ((leaf,),)
middle3 = (leaf, leaf)
fixture7 = (end3, end3)
fixture5 = tuple(sorted((middle3, leaf)))
assert energy(fixture7) == energy(fixture5) is not None
print("7/5 fixture exact tie; common minimal polynomial in z^2:",
      energy(fixture5)[2].as_expr(), flush=True)

shortlist = []
for k, ids in sorted(bins.items()):
    pairs = []
    ties = 0
    for i, j in combinations(ids, 2):
        if orders[i] == orders[j]:
            continue
        u, v = energies[i], energies[j]
        if u == v:
            ties += 1
            continue
        if boxes[u][0] > boxes[v][0]:
            u, v = v, u
        lo = boxes[v][0] - boxes[u][1]
        hi = boxes[v][1] - boxes[u][0]
        assert lo > 0
        pairs.append((lo, hi, i, j, u, v))
    pairs.sort(key=lambda t: t[:4])
    # Prove the ordering through the cutoff, allowing duplicate pairs of
    # energy values. Canonical head order breaks those exact detuning ties.
    for p, q in zip(pairs[:16], pairs[1:17]):
        assert p[1] < q[0] or p[4:] == q[4:]
    for rank, (lo, hi, i, j, u, v) in enumerate(pairs[:16], 1):
        shortlist.append((k, rank, lo, hi, i, j))
    print("bin, heads, distinct energies, excluded unequal-order ties,"
          " positive pairs, selected:", k, len(ids),
          len({energies[i] for i in ids}), ties, len(pairs),
          min(16, len(pairs)), flush=True)

def join(H, J, L):
    assert L >= 1
    P, D = pd(H)
    A, B = pd(J)
    for _ in range(L-1):
        P, D = X*P-D, P
    return P*A-D*B

@cache
def gap_data(P):
    f = compress(P)
    for lower in (4, 0):
        roots = [iv for iv, m in f.intervals(inf=lower, eps=EPS)
                 for _ in range(m)]
        if len(roots) >= 2:
            break
    assert len(roots) >= 2 and roots[-2][0] > 0
    R, beta = sqrt_box(*roots[-1]), sqrt_box(*roots[-2])
    gap = R[0]-beta[1], R[1]-beta[0]
    assert gap[0] > 0
    return gap, R, beta

U = 10**6
def ratio_box(g, baseline):
    return g[0]*U//baseline[1], (g[1]*U+baseline[0]-1)//baseline[0]

print("Root and gap boxes use scale", S, "; ratio boxes use scale", U)
for n in NS:
    comets = []
    for k in range((n-2)//2+1):
        star = (leaf,)*k
        P = join(star, star, n-2*k-1)
        assert P.degree() == n
        comets.append(gap_data(P))
    best_k = min(range(len(comets)), key=lambda k: comets[k][0][0])
    G, CR, CB = comets[best_k]
    assert all(G[1] < c[0][0] for k, c in enumerate(comets) if k != best_k)
    print("\nn, best comet k, G box, lambda1 box, lambda2 box:",
          n, best_k, G, CR, CB, flush=True)

    rows = []
    for bin_id, rank, dlo, dhi, i, j in shortlist:
        L = n+1-orders[i]-orders[j]
        P = join(heads[i], heads[j], L)
        assert P.degree() == n
        g, R, B = gap_data(P)
        rows.append((g, R, B, bin_id, rank, dlo, dhi, i, j, L))
    rows.sort(key=lambda v: v[0])
    losses = sum(g[0] > G[1] for g, *_ in rows)
    wins = [v for v in rows if v[0][1] < G[0]]
    print("finite joins, strict losses, strict wins, unresolved:",
          len(rows), losses, len(wins), len(rows)-losses-len(wins))
    print("certified minimum ratio box per bin:",
          {k: ratio_box((min(v[0][0] for v in rows if v[3] == k),
                         min(v[0][1] for v in rows if v[3] == k)), G)
           for k in sorted({v[3] for v in rows})})
    for v in (wins if wins else rows[:1]):
        g, R, B, k, rank, dlo, dhi, i, j, L = v
        print("finite-ranked witness: ratio box, gap box, lambda1, lambda2:",
              ratio_box(g, G), g, R, B)
        print("bin, detuning rank, detuning box, bridge edges, parent arrays:",
              k, rank, (dlo, dhi), L, parents(heads[i]), parents(heads[j]))
        if wins:
            print("all comet gap boxes by k:", [c[0] for c in comets])
    print("next two gap-ratio boxes:",
          [ratio_box(v[0], G) for v in rows[1:3]], flush=True)
```
