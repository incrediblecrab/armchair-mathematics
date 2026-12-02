```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
import networkx as nx
from sympy import isprime, primitive_root

P = 998244353
MAX_N = 13 + 6 * 15

def evaluator(p, q, n, pole=None):
    w = [0]
    for j in range(1, n + 1):
        den = (1 - pow(q, j, p)) % p
        if not den:
            assert j == pole
        w.append(pow(den, -1, p) if den else 0)

    @cache
    def msg(t):
        a = [1]
        for u in t:
            B, S = msg(u)
            if pole is not None:
                assert len(B) - 1 < pole
            f = (S,) + tuple(-x for x in B[1:])
            out = [0] * (len(a) + len(f) - 1)
            for i, x in enumerate(a):
                for k, y in enumerate(f):
                    out[i+k] += x*y
            a = [x % p for x in out]
        B = (0, *a)
        return B, sum(x*y for x, y in zip(B, w)) % p

    return msg

@cache
def root_field(d):
    k = 1_000_000 // d + 1
    while not isprime(k*d + 1):
        k += 1
    p = k*d + 1
    r = pow(int(primitive_root(p)), k, p)
    assert pow(r, d, p) == 1 and all(pow(r, i, p) != 1 for i in range(1, d))
    return p, r

path = {1: ()}
for i in range(2, 8):
    path[i] = (path[i-1],)

def tree_code(H, L):
    b = len(H)

    @cache
    def side(v, parent):
        return 1 + sum(side(u, v) for u in H[v] if u != parent)

    @cache
    def branch(v, parent):
        return tuple(sorted([branch(u, v) for u in H[v] if u != parent]
                            + [path[L]] * (3 - H.degree(v))))

    # A core side of size t expands to (L+1)t+L, so these are
    # also centroids of the expanded tree. All child sizes are <= n/2.
    roots = [v for v in H if 2*max(side(u, v) for u in H[v]) <= b]
    t = min(branch(v, None) for v in roots)
    side.cache_clear()
    branch.cache_clear()
    return t

def parens(t):
    return '(' + ''.join(map(parens, t)) + ')'

full = [evaluator(P, q, MAX_N) for q in (3, 243)]
overall = Counter()
example = {}
print("Full denominators invertible through", MAX_N)
for b in range(8, 14):
    cores = [H for H in nx.nonisomorphic_trees(b) if max(dict(H.degree()).values()) <= 3]
    counts = Counter()
    products = [1, 1]
    zero_slopes = []
    for L in range(1, 7):
        n = b + L*(b+2)
        if n < 20:
            continue
        ds = (n-2*L-2, n-3*L-2)
        fields = [root_field(d) for d in ds]
        poles = [evaluator(p, r, n, d) for d, (p, r) in zip(ds, fields)]
        d, (p, r) = ds[1], fields[1]
        # At j=3L+2 the new omitted two-core branch is a spider.
        spider = tuple(sorted((path[L], path[L], path[L+1])))
        slope = (-1)**(d-1) * poles[1](spider)[1] % p
        if not slope:
            zero_slopes.append((L, d, p))
        groups = defaultdict(list)
        codes = set()
        for H in cores:
            t = tree_code(H, L)
            assert t not in codes
            codes.add(t)
            c = sum(deg == 1 for _, deg in H.degree())
            twig = sum(H.degree(next(iter(H[v]))) == 2 for v in H if H.degree(v) == 1)
            a, h = (f(t)[1] for f in full)
            # [z^d]B is ((1-q^d) S_T)|_{q=r}: every child is
            # regular there, and d is the only multiple of d up to n.
            rho = []
            for d0, f in zip(ds, poles):
                B, _ = f(t)
                assert len(B) == n+1 and 2*d0 > n
                rho.append(B[d0])
            groups[c].append((a, h, *rho, twig, t, H))
        counts['trees'] += len(codes)
        counts['classes'] += len(groups)
        for c, rows in groups.items():
            for x, y in combinations(rows, 2):
                counts['pairs'] += 1
                da, dh = (x[0]-y[0]) % P, (x[1]-y[1]) % P
                for i, diff in enumerate((da, dh)):
                    products[i] = products[i]*diff**2 % P
                counts['q3_ties'] += int(da == 0)
                counts['q243_ties'] += int(dh == 0)
                if not da and not dh:
                    counts['double_ties'] += 1
                    print("DOUBLE TIE", b, L, c, parens(x[5]), parens(y[5]), flush=True)
                assert x[2] == y[2]
                counts['protected_pole_ties'] += 1
                assert (x[3]-y[3] - slope*(x[4]-y[4])) % p == 0
                counts['next_pole_separations'] += int(x[3] != y[3])
                if n == 20:
                    kind = 'equal next pole' if x[3] == y[3] else 'unequal next pole'
                    if kind not in example:
                        example[kind] = (c, list(zip(ds, fields)), [
                            (sorted(tuple(sorted(e)) for e in row[6].edges()), row[:5])
                            for row in (x, y)])
        for f in poles:
            f.cache_clear()
    for f in full:
        f.cache_clear()
    overall.update(counts)
    print("b", b, "cores", len(cores), dict(counts), "squared-difference products", products,
          "zero slopes", zero_slopes, flush=True)
print("TOTAL", dict(overall))
for kind, data in example.items():
    print("order 20:", kind, "(cherries, (d,(p,r)) list, (core edges,(S3,S243,Rprotected,Rnext,twigs)) list)", data)
```
