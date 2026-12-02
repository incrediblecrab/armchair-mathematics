```python
from itertools import combinations, permutations, product
from functools import cache
from math import comb, factorial
from time import monotonic

def core_ranks(name):
    if name == "Vamos":
        pairs = [3 << (2*i) for i in range(4)]
        banned = {pairs[i] | pairs[j] for i, j in combinations(range(4), 2)
                  if (i, j) != (2, 3)}
        return [min(4, s.bit_count()) - (s in banned) for s in range(256)]
    # K4 edges in lexicographic order on vertices 0,1,2,3; omit row 3.
    cols = (3, 5, 1, 6, 2, 4) if name == "K4" else tuple(range(1, 8))
    ranks = []
    for s in range(1 << len(cols)):
        span = {0}
        for i, v in enumerate(cols):
            if s >> i & 1:
                span |= {u ^ v for u in span}
        ranks.append(len(span).bit_length() - 1)
    return ranks

def pair_orbits(rank):
    n = len(rank).bit_length() - 1
    bad = {s for s, r in enumerate(rank) if r < min(s.bit_count(), rank[-1])}
    supports = [tuple(i for i in range(n) if s >> i & 1) for s in bad]
    autos = [p for p in permutations(range(n))
             if all(sum(1 << p[i] for i in t) in bad for t in supports)]
    todo = set(combinations(range(n), 2))
    ans = []
    while todo:
        i, j = min(todo)
        orb = {tuple(sorted((p[i], p[j]))) for p in autos}
        ans.append(((i, j), len(orb)))
        todo -= orb
    return ans

def variations(signs):
    return sum(a != b for a, b in zip(signs, signs[1:]))

@cache
def sturm(g):
    # Normal-degree subresultant PRS, scaled by POSITIVE factors to be Sturm.
    # An abnormal degree drop or a nonconstant gcd takes the square-free path.
    p = list(reversed(g))
    d = len(p) - 1
    if not d:
        return (0, 0, 0)
    q = [v*(d-i) for i, v in enumerate(p[:-1])]
    seq = [p, q]
    den = 1
    while len(q) > 1:
        a, b = p[0], q[0]
        u = b*p[1] - a*q[1]
        nums = [(a*v - b*t)*b + u*w
                for t, v, w in zip(p[2:], q[2:]+[0], q[1:])]
        if nums[0] == 0:
            import sympy as sp
            z = sp.Symbol("z")
            f = sp.Poly.from_list(list(reversed(g)), z, domain=sp.QQ).sqf_part()
            seq = [h.all_coeffs() for h in f.sturm()]
            d = f.degree()
            break
        r = []
        for v in nums:
            c, rem = divmod(v, den)
            assert rem == 0
            r.append(c)
        seq.append(r)
        p, q, den = q, r, b*b
    left, right = [], []
    for row in seq:
        left.append(bool(row[0]*(-1)**(len(row)-1) > 0))
        i = next(i for i, v in enumerate(reversed(row)) if v)
        right.append(bool(row[-1-i]*(-1)**i > 0))
    return (d, variations(left), variations(right))

assert sturm((6, 11, 6, 1)) == (3, 3, 0)
assert sturm((1, 2, 1)) == (1, 1, 0)
assert sturm((1, 0, 1))[1] == sturm((1, 0, 1))[2]

names = ("K4", "Fano", "Vamos")
ranks = {name: core_ranks(name) for name in names}
orbits = {name: pair_orbits(ranks[name]) for name in names}
all_g = {name: set() for name in names}
full_g = {name: set() for name in names}
stats = {name: [0, 0, 0] for name in names}
start = monotonic()

def box(name, cap, pair=None):
    rank = ranks[name]
    n = len(cap)
    coloops = [sum(1 << i for i in range(n)
                   if s >> i & 1 and rank[s ^ (1 << i)] < rank[s])
               for s in range(1 << n)]
    D = sum(cap) - rank[-1]
    # Each coefficient is <= 2^D times the number of maximal chains
    # (Theorem 4.9 and the flat labeling); a chain is determined by its labels.
    width = factorial(sum(cap)).bit_length() + D + 2
    X = 1 << width
    mask = X - 1
    powers = [1 << (width*i) for i in range(D+1)]
    stride = 1
    axes = []
    for c in reversed(cap):
        block = (c+1)*stride
        links = [[((v-k)*stride, comb(v, k)) for k in range(v)] for v in range(c+1)]
        axes.append((block, links, [0]*block, [0]*block))
        stride = block
    axes.reverse()

    @cache
    def gamma(r, hp):
        if r == 0:
            assert hp == 1
            return (1,)
        assert hp > 0 and hp >> (r*width) == 0
        h = [(hp >> (i*width)) & mask for i in range(r)]
        assert h == h[::-1] and h[0] > 0
        g = []
        for i in range((r-1)//2+1):
            g.append(h[i] - sum(t*comb(r-1-2*k, i-k) for k, t in enumerate(g)))
        assert min(g) >= 0
        while not g[-1]:
            g.pop()
        return tuple(g)

    retained = full = exceptional = 0
    samples = {}
    if pair is None:
        examples = {(1,)*n, tuple(1+i%3 for i in range(n))}
    else:
        i, j = pair
        examples = {tuple(3 if k == i else 5 if k == j else 1 for k in range(n))}
    for idx, j in enumerate(product(*(range(c+1) for c in cap))):
        # Axis-wise binomial transforms. Taking a strict step on axis i
        # after transforming axes <i partitions all proper subvectors.
        parts = []
        U = V = 0
        for v, (block, links, A, B) in zip(j, axes):
            pos = idx % block
            du = dv = 0
            for off, w in links[v]:
                du += w*A[pos-off]
                dv += w*B[pos-off]
            parts.append((pos, du, dv, A, B))
            U += du
            V += dv
        supp = sum(1 << i for i, v in enumerate(j) if v)
        ones = sum(1 << i for i, v in enumerate(j) if v == 1)
        if coloops[supp] & ones:
            a = b = 0
        else:
            r = sum(j)-rank[supp]
            if not supp:
                a = 1
            else:
                # A stores (-1)^r H(X), B stores X^(D-r) times that value.
                shift = width*(r+1-D)
                v = V << shift if shift >= 0 else V >> (-shift)
                t, rem = divmod(v-U, X-1)
                assert rem == 0
                a = powers[r]-t
            b = a << (width*(D-r))
            g = gamma(r, -a if r & 1 else a)
            triple = sturm(g)
            d = len(g)-1
            if triple[1]-triple[2] != triple[0]:
                print("FAIL", name, "j", j, "rank", r, "Gamma ascending", g,
                      "(squarefree degree,V(-inf),V(0-))", triple, flush=True)
                raise SystemExit
            exceptional += triple != (d, d, 0)
            retained += 1
            all_g[name].add(g)
            if min(j):
                full += 1
                full_g[name].add(g)
            if j in examples:
                samples[j] = (r, g, triple)
            if j == cap:
                endpoint = (r, d, g[0], g[-1], triple)
        for pos, du, dv, A, B in parts:
            A[pos], B[pos] = a, b
            a += du
            b += dv
    gamma.cache_clear()
    stats[name][0] += retained
    stats[name][1] += full
    stats[name][2] += exceptional
    print(name, "cube" if pair is None else pair, "retained/full", retained, full,
          "endpoint (r,d,g0,gd,Sturm)", endpoint, "controls", samples,
          "seconds", round(monotonic()-start, 1), flush=True)

for name in names:
    n = len(ranks[name]).bit_length()-1
    box(name, (3,)*n)
for name in names:
    n = len(ranks[name]).bit_length()-1
    print(name, "pair representatives and orbit sizes", orbits[name], flush=True)
    for pair, size in orbits[name]:
        box(name, tuple(16 if i in pair else 1 for i in range(n)), pair)
    labelled = 3**n + 13*n + (15**2-2**2)*comb(n, 2)
    print("DONE", name, "distinct labelled full vectors", labelled,
          "distinct Gamma full/all", len(full_g[name]), len(all_g[name]),
          "retained visits/full visits/nonstandard triples", stats[name], flush=True)
```
