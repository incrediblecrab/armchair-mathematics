```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb
from sympy.polys.domains import ZZ
from sympy.polys.rings import ring

R, t = ring("t", ZZ)
L = (6, 5, 4, 1)
targets = ((5, 4, 3, 2, 2), (4, 4, 3, 3, 2))
ks = (2, 3, 5)

def dominates(a, b):
    return sum(a) == sum(b) and all(
        sum(a[:i]) >= sum(b[:i]) for i in range(1, len(b) + 1)
    )

@cache
def strips(a, r):
    bounds = [range(lo, hi + 1) for lo, hi in zip(a[1:] + (0,), a)]
    return tuple(tuple(x for x in b if x) for b in product(*bounds)
                 if sum(a) - sum(b) == r)

@cache
def bracket(e):
    return R.from_dict({(j,): 1 for j in range(e)})

@cache
def hooks(a, k):
    return tuple(k * (v-j) + sum(w >= j for w in a[i+1:]) + 1
                 for i, v in enumerate(a) for j in range(1, v+1))

@cache
def diagonal(a, k):
    p = R.one
    for e in hooks(a, k):
        p = p * bracket(e)
    return p

@cache
def edge(a, b, k):
    old = b + (0,) * (len(a) - len(b))
    rows = [i for i in range(len(a)) if a[i] > old[i]]
    cols = {j for i in rows for j in range(old[i]+1, a[i]+1)}
    E = Counter()
    if k is None:
        # Theorem 2.3: the box immediately left of the first new entry.
        for i in rows:
            j = old[i]
            if j and j not in cols:
                E[1 + sum(w >= j for w in old[i+1:])] += 1
    else:
        # Normalized integral hooks times the monic strip weight
        # prod_{s in R\C} b_b(s)/b_a(s), b = lower_hook/upper_hook.
        E.update(hooks(a, k))
        E.subtract(hooks(b, k))
        E[1] -= sum(a) - sum(b)
        for i in rows:
            for j in range(1, old[i]+1):
                if j in cols:
                    continue
                leg = sum(w >= j for w in old[i+1:])
                for shape, sign in ((old, 1), (a, -1)):
                    arm = shape[i] - j
                    E[k*arm + leg + 1] += sign
                    E[k*(arm+1) + leg] -= sign
    return tuple(sorted((e, v) for e, v in E.items() if v))

@cache
def binprod(exps):
    p = R.one
    for e, n in exps:
        assert n > 0
        p = p * (1 - t**e)**n
    return p

@cache
def mon(a, b, k):
    # k=None gives monomial coefficients of the Hall-Littlewood P itself.
    if not dominates(a, b):
        return R.zero
    if a == b:
        return R.one if k is None else diagonal(a, k)
    terms = []
    den = Counter()
    for u in strips(a, b[-1]):
        p = mon(u, b[:-1], k)
        if p:
            ex = dict(edge(a, u, k))
            terms.append((p, ex))
            for e, v in ex.items():
                den[e] = max(den[e], -v)
    D = tuple(sorted((e, n) for e, n in den.items() if n))
    num = R.zero
    for p, ex in terms:
        n = den.copy()
        n.update(ex)
        assert all(v >= 0 for v in n.values())
        num = num + p * binprod(tuple(sorted((e, v) for e, v in n.items() if v)))
    return num.exquo(binprod(D))

def transfers(mu):
    caps = tuple(sum(L[:i]) - sum(mu[:i]) for i in range(1, 5))
    roots = tuple(combinations(range(5), 2))
    by_source = defaultdict(Counter)
    sources = set()
    patterns = 0

    def visit(h, cuts, m, r):
        nonlocal patterns
        if h == len(roots):
            d = (0,) + cuts + (0,)
            beta = tuple(mu[i] + d[i+1] - d[i] for i in range(5))
            b = tuple(sorted((v for v in beta if v), reverse=True))
            if min(beta) < 0 or not dominates(L, b):
                return
            patterns += 1
            sources.add(beta)
            for s in range(r+1):
                by_source[b][m-r+s] += (-1)**(r-s) * comb(r, s)
            return
        i, j = roots[h]
        cap = min(caps[p]-cuts[p] for p in range(i, j))
        for v in range(cap+1):
            nxt = tuple(c + (v if i <= p < j else 0) for p, c in enumerate(cuts))
            visit(h+1, nxt, m+v, r+int(v > 0))

    visit(0, (0, 0, 0, 0), 0, 0)
    weights = {b: R.from_dict({(i,): x for i, x in w.items() if x})
               for b, w in by_source.items()}
    print("mu, caps, contributing transfer patterns, ordered sources, sorted sources:",
          mu, caps, patterns, len(sources), len(weights), flush=True)
    return weights

parts = sorted({tuple(v for v in reversed(a) if v)
                for a in combinations_with_replacement(range(7), 5) if sum(a) == 16},
               reverse=True)
polys = {}
for mu in targets:
    W = transfers(mu)
    interval = [a for a in parts if dominates(L, a) and dominates(a, mu)]
    for k in ks:
        C = sum((w * mon(L, b, k) for b, w in W.items() if w), R.zero)
        # Independent extraction: descend the dominance interval, eliminating
        # against the monic Hall-Littlewood monomial coefficients of Theorem 2.3.
        A = {}
        for a in interval:
            A[a] = mon(L, a, k) - sum(
                (v * mon(s, a, None) for s, v in A.items() if dominates(s, a)),
                R.zero)
        assert C == A[mu]
        polys[mu, k] = C
        hi = int(C.degree())
        co = [int(C.get((i,), 0)) for i in range(hi+1)]
        lo = next(i for i, x in enumerate(co) if x)
        print("k, support bounds, endpoints, interior zeros, negatives, sum:",
              k, (lo, hi), (co[lo], co[hi]), co[lo:hi+1].count(0),
              [(i, x) for i, x in enumerate(co) if x < 0], sum(co), flush=True)
        # Lossless compact encoding: C = t^lo * product [h]_t * residual.
        res = C.exquo(t**lo)
        factors = []
        for h in range(int(res.degree())+1, 1, -1):
            while int(res.degree()) >= h-1:
                q, rem = res.div(bracket(h))
                if rem:
                    break
                factors.append(h)
                res = q
        rc = [int(res.get((i,), 0)) for i in range(int(res.degree())+1)]
        print("exact encoding (lo, bracket indices, residual ascending):",
              (lo, factors, rc), flush=True)
```
