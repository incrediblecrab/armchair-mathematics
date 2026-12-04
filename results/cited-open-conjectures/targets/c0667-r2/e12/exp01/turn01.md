```python
from functools import cache
from fractions import Fraction
from itertools import chain, combinations_with_replacement, product
import networkx as nx

B = 28
D = 1 << B
T = 3 * D // 65536
F = 1 << 54

# p[j] is the coefficient of x^(order-2j); trailing zeros are omitted.
def mul(p, q):
    v = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            v[i+j] += a*b
    return tuple(v)

def join(p, m, q, n):
    v = list(mul(p, q))
    w = mul(m, n)
    v.extend([0] * max(0, 1 + len(w) - len(v)))
    for j, a in enumerate(w, 1):
        v[j] -= a
    return tuple(v)

size, kids, P, M, end = [], [], [], [], [0]

def forests(s, limit):
    if not s:
        yield ()
        return
    for i in range(min(limit + 1, end[s])):
        for rest in forests(s - size[i], i):
            yield (i,) + rest

def rooted(c):
    p = m = (1,)
    for i in c:
        p, m = join(p, m, P[i], M[i]), mul(m, P[i])
    return p, m

for s in range(1, 14):
    for c in forests(s - 1, len(size) - 1):
        p, m = rooted(c)
        size.append(s)
        kids.append(c)
        P.append(p)
        M.append(m)
    end.append(len(size))

counts = [end[s] - end[s-1] for s in range(1, 14)]
assert counts == [1,1,2,4,9,20,48,115,286,719,1842,4766,12486]
print("rooted counts:", counts, flush=True)

@cache
def scaled(p, bits):
    return tuple(c << (2*bits*j) for j, c in enumerate(p))

def above(p, a, bits):
    # Positive eigenvalues squared are all the roots of the reduced
    # matching polynomial. Translate by (a/2^bits)^2; Descartes is
    # exact since every root is real. Multiplicities are retained.
    assert a > 0
    z = a*a
    v = [1]
    for c in scaled(p, bits)[1:]:
        v.append(v[-1])
        for j in range(len(v)-2, 0, -1):
            v[j] = v[j]*z + v[j-1]
        v[0] = v[0]*z + c
    signs = [x > 0 for x in v if x]
    return sum(a != b for a, b in zip(signs, signs[1:]))

@cache
def upper(p, rank, bits):
    # Least positive odd numerator above the requested eigenvalue.
    # No odd/2^bits can be an adjacency eigenvalue (algebraic integer).
    lo, hi = -1, 3 << bits
    assert above(p, 2*hi+1, bits) < rank
    while hi - lo > 1:
        mid = (lo + hi)//2
        if above(p, 2*mid+1, bits) < rank:
            hi = mid
        else:
            lo = mid
    return 2*hi + 1

Q = [upper(p, 1, B) for p in P]
print("certified branch-radius upper bounds; distinct numerators:", len(set(Q)), flush=True)

def at(a):
    assert a > 0 and a % 2
    z = a*a
    @cache
    def det(s, p):
        v = 1
        for c in scaled(p, B)[1:]:
            v = v*z + c
        return v * a**(s - 2*(len(p)-1))
    @cache
    def green(i):
        return Fraction(D*det(size[i]-1, M[i]), det(size[i], P[i]))
    @cache
    def neg(p):
        return above(p, a, B)
    return green, neg

@cache
def parts(n, h):
    if n == 0:
        return ((),)
    if h == 0:
        return ()
    if h > n:
        return parts(n, n)
    return tuple((((h, c),) if c else ()) + tail
                 for c in range(n//h + 1) for tail in parts(n-c*h, h-1))

def others(n, pools):
    for partition in parts(n, 12):
        if all(pools[s] for s, _ in partition):
            groups = (combinations_with_replacement(pools[s], c) for s, c in partition)
            for pick in product(*groups):
                yield tuple(chain.from_iterable(pick))

# Buckets: one-branch upper screen, full upper screen, lower-shift
# inertia screen, and survivors requiring both root isolations.
finalists = []
vstat = [0]*4
ways = [1] + [0]*25
pools = [[] for _ in range(13)]
for b in sorted(range(end[12]), key=lambda i: (Q[i], i)):
    s = size[b]
    pools[s].append(b)
    for j in range(s, 26):
        ways[j] += ways[j-s]
    group = ways[25-s]  # remove one copy of the largest branch
    if not group:
        continue
    a = Q[b] + T
    x = Fraction(a, D)
    gu, _ = at(a)
    gb = gu(b)
    if gb > x:
        vstat[0] += group
        continue
    low = Q[b] - 2 - T
    y = Fraction(low, D)
    gl, ng = at(low)
    lb, nb = gl(b), ng(P[b])
    seen = 0
    for rest in others(25-s, pools):
        seen += 1
        if sum(map(gu, rest), gb) > x:
            vstat[1] += 1
        elif nb + sum(ng(P[i]) for i in rest) + (sum(map(gl, rest), lb) > y) <= 1:
            vstat[2] += 1
        else:
            vstat[3] += 1
            finalists.append(("vertex", (b,) + rest))
    assert seen == group
assert sum(vstat) == 201837109
print("unique centroid buckets:", vstat, "total:", sum(vstat), flush=True)

estat = [0]*4
halves = sorted(range(end[12], end[13]), key=lambda i: (Q[i], i))
for j, b in enumerate(halves):
    a = Q[b] + T
    x = Fraction(a, D)
    gu, _ = at(a)
    gb = gu(b)
    # At x all halves are positive definite, and every root Green
    # function is >= 1/x. A product > 1 gives lambda_1 > x.
    if gb > x:
        estat[0] += j+1
        continue
    low = Q[b] - 2 - T
    gl, ng = at(low)
    pivot = 1 / gl(b)
    base = ng(P[b]) - int(pivot < 0)
    inv = 1 / gb
    for k in range(j+1):
        i = halves[k]
        if gu(i) > inv:
            estat[1] += 1
        # Eliminating half i changes the root pivot of b from
        # pivot to pivot-gl(i), leaving all its other pivots alone.
        elif base + ng(P[i]) + (pivot < gl(i)) <= 1:
            estat[2] += 1
        else:
            estat[3] += 1
            finalists.append(("edge", (b, i)))
assert sum(estat) == 77956341
assert sum(vstat) + sum(estat) == 279793450
print("centroid edge buckets:", estat, "total:", sum(estat), flush=True)

def attach(G, i, parent=None):
    v = len(G)
    G.add_node(v)
    if parent is not None:
        G.add_edge(parent, v)
    for h in kids[i]:
        attach(G, h, v)
    return v

def comet(k):
    ell = 26-2*k
    G = nx.path_graph(ell)
    for v in (0, ell-1):
        for _ in range(k):
            G.add_edge(v, len(G))
    return G

comets = [comet(k) for k in range(13)]
cut = 3*F//65536
below = []
for kind, c in finalists:
    G = nx.Graph()
    if kind == "vertex":
        G.add_node(0)
        for i in c:
            attach(G, i, 0)
        p, _ = rooted(c)
    else:
        b, i = c
        attach(G, b)
        attach(G, i, 0)
        p = join(P[b], M[b], P[i], M[i])
    assert len(G) == 26 and nx.is_tree(G)
    label = [k for k in range(13) if nx.is_isomorphic(G, comets[k])]
    u, v = (upper(p, rank, 54) for rank in (1, 2))
    assert [above(p, a, 54) for a in (v-2, v, u-2, u)] == [2,1,1,0]
    L, U = u-v-2, u-v+2
    print("isolated:", kind, "comet k:", label, "strict 2^54 root intervals:",
          (u-2,u), (v-2,v), "strict gap interval:", (L,U), flush=True)
    assert U <= cut or L >= cut
    if U <= cut:
        below.append((L,U,label))
        print("below cutoff; edge list:", sorted(G.edges()), flush=True)
print("census:", sum(vstat)+sum(estat), "2^54 cutoff:", cut,
      "below cutoff, sorted:", sorted(below), flush=True)
```
