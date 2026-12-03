```python
from functools import cache
from itertools import combinations
from math import factorial, prod
from collections import Counter
from sympy import ZZ
from sympy.polys.rings import ring

R, q = ring("q", ZZ)

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((i,) + tail for i in range(min(n, cap), 0, -1)
                 for tail in parts(n-i, i))

@cache
def dominates(a, b):
    x = y = 0
    for i in range(max(len(a), len(b))):
        x += a[i] if i < len(a) else 0
        y += b[i] if i < len(b) else 0
        if x < y:
            return False
    return True

@cache
def subshapes(a):
    if not a:
        return ((),)
    return ((),) + tuple((j,) + b for j in range(1, a[0]+1)
                         for b in subshapes(tuple(min(j, v) for v in a[1:])))

@cache
def skew_data(a):
    stride = sum(a) + 1
    def mask(s):
        return sum(((1 << r)-1) << (stride*i) for i, r in enumerate(s))
    full = mask(a)
    out = {}
    for k in subshapes(a):
        s = full ^ mask(k)
        horizontal = s & (s << 1)
        if horizontal & (horizontal << stride):
            continue
        h = horizontal.bit_count()
        v = (s & (s << stride)).bit_count()
        out[k] = (h, v, s.bit_count()-h-v)
    return out

@cache
def basis_term(c, shift):
    return (1-q)**c * q**shift

@cache
def K(lam, nu):
    # A skew diagram containing a square gives zero at x-y.
    # Otherwise its value is (x-y)^components x^horizontal (-y)^vertical.
    a, b = skew_data(nu), skew_data(lam)
    terms = Counter()
    for k in a.keys() & b.keys():
        h, v, c = a[k]
        _, w, e = b[k]
        terms[c+e, h+w] += (-1)**(v+c+w)
    return sum((z*basis_term(*key) for key, z in terms.items() if z), R.zero)

@cache
def eps(s):
    return 1 + (1-q)*sum(((q**v-1)*q**i for i, v in enumerate(s)), R.zero)

@cache
def qint(b):
    assert b > 0
    return sum((q**i for i in range(b)), R.zero)

def packed_schur(rho, targets):
    A = sum(r*(r-1)//2 for r in rho)
    top = q**A
    for i, r in enumerate(rho):
        for j in range(r):
            leg = sum(v > j for v in rho[i+1:])
            top *= qint(leg+1-(r-1-j))
    ans = {rho: top}
    for lam in targets:
        assert K(lam, lam) == eps(lam)
        if lam == rho:
            continue
        rhs = sum((K(lam, nu)*p for nu, p in ans.items()
                   if dominates(nu, lam)), R.zero)
        den = eps(rho)-eps(lam)
        assert den
        ans[lam] = rhs.exquo(den)
    return ans

def graph_schur(rho, targets, D):
    n = sum(rho)
    lengths = [sum(r >= j for r in rho) for j in range(rho[0], 0, -1)]
    adj = [0]*n
    def edge(i, j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    start = 0
    for i, size in enumerate(lengths):
        for j in range(size):
            v = start+j
            for u in range(start, v):
                edge(u, v)
            leg = sum(a > j for a in lengths[:i])
            assert not leg or leg <= lengths[i-1]
            for u in range(start-leg, start):
                edge(u, v)
        start += size
    assert sum(m.bit_count() for m in adj) == 2*D
    earlier = [(m & ((1 << i)-1)).bit_count() for i, m in enumerate(adj)]
    assert all((m & ((1 << i)-1)) == ((1 << earlier[i])-1) << (i-earlier[i])
               for i, m in enumerate(adj))

    # Consecutive true twins cannot occur in the same P-tableau row.
    # Permuting their labels never changes validity or external inversions.
    groups = []
    for i in range(n):
        if groups and (adj[i] | (1 << i)) == (adj[i-1] | (1 << (i-1))):
            groups[-1].append(i)
        else:
            groups.append([i])
    g = len(groups)
    cap = tuple(map(len, groups))
    adjacent = [[bool(adj[a[0]] & (1 << b[0])) for b in groups] for a in groups]
    stride = [prod(v+1 for v in cap[:i]) for i in range(g)]
    bits = factorial(n).bit_length()+1
    base = 1 << bits
    twin_factor = prod(sum(base**j for j in range(k))
                       for m in cap for k in range(1, m+1))
    rows = {k: [r for r in combinations(range(g), k)
                if all(not adjacent[i][j] for i, j in combinations(r, 2))]
            for k in range(1, rho[0]+1)}

    @cache
    def legal(prev, k):
        # English tableau: no upper entry is strictly greater in P
        # than the entry immediately below it.
        return tuple((i, r, sum(stride[j] for j in r))
                     for i, r in enumerate(rows[k])
                     if all(u <= v or adjacent[u][v] for u, v in zip(prev, r)))

    @cache
    def step(state, k):
        used = [(state//s) % (m+1) for s, m in zip(stride, cap)]
        inv = [sum(used[j] for j in range(i+1, g) if adjacent[i][j])
               for i in range(g)]
        return tuple(bits*sum(inv[i] for i in r) if all(used[i] < cap[i] for i in r)
                     else -1 for r in rows[k])

    @cache
    def dp(state, prev, tail):
        if not tail:
            return 1
        k = tail[0]
        shifts = step(state, k)
        return sum(dp(state+inc, row, tail[1:]) << shifts[idx]
                   for idx, row, inc in legal(prev, k) if shifts[idx] >= 0)

    ans = {}
    for lam in targets:
        value = dp(0, (), lam)*twin_factor
        digits = []
        for d in range(D+1):
            digits.append(value & (base-1))
            value >>= bits
        assert not value
        ans[lam] = digits
    dp.cache_clear()
    step.cache_clear()
    legal.cache_clear()
    return ans, earlier

def scan(rho):
    n = sum(rho)
    A = sum(r*(r-1)//2 for r in rho)
    S = sum((i+1)*r for i, r in enumerate(rho))
    D = A+S-n
    targets = [p for p in parts(n, n) if dominates(rho, p)]
    # Outside dominance both sides vanish: the first k tableau rows
    # use at most min(k, clique_size) vertices of each original row.
    actual = packed_schur(rho, targets)
    graph, earlier = graph_schur(rho, targets, D)
    stats = Counter(sources=1, targets=len(targets))
    first = neg = None
    for lam in targets:
        p = actual[lam]
        assert all(0 <= d <= D for (d,) in p)
        a = [int(p.get((d,), 0)) for d in range(D+1)]
        b = graph[lam]
        assert a == a[::-1] and b == b[::-1]
        stats["positive"] += sum(x > 0 for x in a)
        stats["zero"] += a.count(0)
        stats["negative"] += sum(x < 0 for x in a)
        if neg is None and min(a) < 0:
            d = next(i for i, x in enumerate(a) if x < 0)
            neg = (rho, lam, d, a[d])
        diff = [d for d in range(D+1) if a[d] != b[d]]
        if diff:
            stats["bad_targets"] += 1
            stats["bad_degrees"] += len(diff)
            if first is None:
                d = diff[0]
                first = dict(rho=rho, lam=lam, S=S, D=D, d=d, actual=a[d],
                             graph=b[d], earlier_neighbors=earlier,
                             actual_polynomial_ascending=a,
                             graph_polynomial_ascending=b)
    stats["bad_sources"] = int(first is not None)
    column = actual[(1,)*n]
    colcheck = prod(qint(i+j+1) for i, r in enumerate(rho) for j in range(r))
    assert column == colcheck
    return stats, first, neg

total = Counter()
earliest = firstneg = None
for n in list(range(1, 13)) + [18]:
    sources = ([s for s in parts(n, n)
                if all(a-b <= 1 for a, b in zip(s, s[1:] + (0,)))]
               if n != 18 else [(3,3,3,2,2,2,2,1)])
    subtotal = Counter()
    first_here = None
    for rho in sources:
        stats, first, neg = scan(rho)
        subtotal.update(stats)
        if first and first_here is None:
            first_here = first
        if neg and firstneg is None:
            firstneg = neg
    print("n", n, dict(subtotal), flush=True)
    if first_here and (earliest is None or n == 18):
        print("first mismatch (descending lex sources and targets, ascending degree):",
              first_here, flush=True)
    earliest = earliest or first_here
    total.update(subtotal)
print("TOTAL", dict(total), "first negative actual coefficient:", firstneg)
```
