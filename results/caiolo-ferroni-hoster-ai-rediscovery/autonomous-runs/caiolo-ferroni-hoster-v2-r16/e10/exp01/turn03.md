```python
from collections import Counter, defaultdict
from math import comb
from time import monotonic
import sympy as sp

start = monotonic()
P = range(1, 32)
FULL = (1 << 31) - 1
bit = [0] + [1 << (p-1) for p in P]
hyper = [sum(bit[p] for p in P if (p & h).bit_count() % 2 == 0) for h in P]
inc = [()] + [tuple(i for i, h in enumerate(hyper) if bit[p] & h) for p in P]

def columns(s):
    while s:
        b = s & -s
        yield b.bit_length()
        s ^= b

def colors(s):
    weights = [1 << (4 * (s & h).bit_count()) for h in hyper]
    return (-1,) + tuple(2*sum(weights[i] for i in inc[p]) + bool(s & bit[p]) for p in P)

def basis_plan(c):
    span, plan = (0,), []
    for _ in range(5):
        cells = defaultdict(list)
        for p in P:
            if p not in span:
                cells[tuple(c[p ^ a] for a in span)].append(p)
        pattern = min(cells, key=lambda x: (len(cells[x]), x))
        plan.append(pattern)
        p = cells[pattern][0]
        span += tuple(p ^ a for a in span)
    return plan

def isomorphic(plan, c):
    cells = defaultdict(list)
    for p in P:
        cells[c[p]].append(p)
    def extend(i, span):
        pattern = plan[i]
        for p in cells[pattern[0]]:
            if p in span:
                continue
            image = tuple(p ^ a for a in span)
            if all(c[q] == v for q, v in zip(image, pattern)):
                if i == 4 or extend(i+1, span+image):
                    return True
        return False
    return extend(0, (0,))

levels, sizes, down = [[0]], [[1]], [[{}]]
for k in range(1, 32):
    incoming = defaultdict(Counter)
    for j, s in enumerate(levels[-1]):
        for p in columns(FULL ^ s):
            incoming[s | bit[p]][j] += 1
    reps, buckets, ups = [], defaultdict(list), []
    for s in sorted(incoming):
        c = colors(s)
        bucket = buckets[tuple(sorted(c[1:]))]
        for i, plan in bucket:
            if isomorphic(plan, c):
                break
        else:
            i = len(reps)
            reps.append(s)
            ups.append(Counter())
            bucket.append((i, basis_plan(c)))
        ups[i].update(incoming[s])
    mass, deletions = [], []
    for u in ups:
        edges = {j: m*sizes[-1][j] for j, m in u.items()}
        n, rem = divmod(sum(edges.values()), k)
        assert not rem and 9999360 % n == 0
        assert all(e % n == 0 for e in edges.values())
        d = {j: e//n for j, e in edges.items()}
        assert sum(d.values()) == k
        mass.append(n)
        deletions.append(d)
    assert sum(mass) == comb(31, k)
    levels.append(reps)
    sizes.append(mass)
    down.append(deletions)

assert sum(map(len, levels)) == 1372
print("Rebuilt 1372 orbits; all 32 binomial mass checks passed.", flush=True)

def rank(s):
    basis = [0]*5
    for v in columns(s):
        while v:
            j = v.bit_length()-1
            if not basis[j]:
                basis[j] = v
                break
            v ^= basis[j]
    return sum(bool(v) for v in basis)

ranks = [[rank(s) for s in layer] for layer in levels]
cyclic = [[all(ranks[k-1][j] == ranks[k][i] for j in down[k][i])
           for i in range(len(layer))] for k, layer in enumerate(levels)]

def gamma(h):
    d = len(h)-1
    assert h == h[::-1]
    rem, g = list(h), []
    for i in range(d//2 + 1):
        a = rem[i]
        g.append(a)
        for j in range(d-2*i+1):
            rem[i+j] -= a*comb(d-2*i, j)
    assert not any(rem)
    while len(g) > 1 and not g[-1]:
        g.pop()
    return tuple(g)

t = sp.Symbol("t")
def variations(signs):
    nonzero = [s for s in signs if s]
    return sum(a != b for a, b in zip(nonzero, nonzero[1:]))

def sturm_negative(f):
    seq = [f, f.diff()]
    while seq[-1].degree() > 0:
        a, b = seq[-2:]
        bpos = b if b.LC() > 0 else -b
        c = -a.prem(bpos)
        assert not c.is_zero
        seq.append(c.primitive()[1])
    vm = variations([int(sp.sign(q.LC())) * (-1)**q.degree() for q in seq])
    vz = variations([int(sp.sign(q.TC())) for q in seq])
    return vm, vz

certs = {}
def certify(g):
    if g not in certs:
        p = sp.Poly.from_list(list(reversed(g)), gens=t, domain=sp.ZZ)
        assert p.TC() > 0
        data = tuple((int(f.degree()), int(m), *sturm_negative(f))
                     for f, m in p.sqf_list()[1])
        assert sum(d*m for d, m, _, _ in data) == len(g)-1
        certs[g] = data
    return certs[g]

H = [[None]*len(layer) for layer in levels]
core = [[None]*len(layer) for layer in levels]
H[0][0] = (1,)
failures = []
cyclic_by_rank, all_by_rank = Counter(), Counter()
gamma_repeats, minus_one = Counter(), Counter()
labeled_cyclic = checks = 0

for k, layer in enumerate(levels):
    for i, s in enumerate(layer):
        r = k-ranks[k][i]
        all_by_rank[r] += 1
        if not cyclic[k][i]:
            cores = {core[k-1][u] for u in down[k][i] if ranks[k-1][u] < ranks[k][i]}
            assert len(cores) == 1
            a, b = core[k][i] = cores.pop()
            assert a-ranks[a][b] == r
            H[k][i] = H[a][b]
            continue
        core[k][i] = (k, i)
        cyclic_by_rank[r] += 1
        labeled_cyclic += sizes[k][i]
        if k:
            cnt = {i: 1}
            sums = defaultdict(lambda: [0]*(r+1))
            for j in range(1, k+1):
                n = k-j
                paths = defaultdict(int)
                for u, count in cnt.items():
                    for v, m in down[n+1][u].items():
                        paths[v] += count*m
                assert all(x % j == 0 for x in paths.values())
                cnt = {v: x//j for v, x in paths.items()}
                assert sum(cnt.values()) == comb(k, j)
                checks += 1
                for v, count in cnt.items():
                    if cyclic[n][v]:
                        d = r-(n-ranks[n][v])
                        assert 1 <= d <= r
                        row = sums[d]
                        for ell, a in enumerate(H[n][v]):
                            row[ell] += count*a

            h = [0]*(r+1)
            h[r] = (-1)**r
            for d, row in sums.items():
                sign = -(-1)**d
                for ell, a in enumerate(row):
                    if a:
                        assert ell+d <= r
                        for z in range(ell, ell+d+1):
                            h[z] += sign*a
            assert h.pop() == 0 and h[0] == h[-1] > 0
            H[k][i] = tuple(h)

        h = H[k][i]
        g = gamma(h)
        data = certify(g)
        counted = sum(m*(vm-vz) for deg, m, vm, vz in data)
        if counted != len(g)-1 or min(g) < 0:
            failures.append((list(columns(s)), r, h, g, data))
        gamma_repeats[sum(deg*(m-1) for deg, m, vm, vz in data)] += 1
        minus_one[len(h)-1-2*(len(g)-1)] += 1

assert all(h is not None for layer in H for h in layer)
full_g = gamma(H[31][0])
print("Cyclic orbit counts by size:", [sum(layer) for layer in cyclic])
print("Cyclic orbits:", sum(cyclic_by_rank.values()), "labeled mass:", labeled_cyclic)
print("Cyclic orbit counts by dual rank:", sorted(cyclic_by_rank.items()))
print("All orbit counts by dual rank, including duals with loops:", sorted(all_by_rank.items()))
print("Certified deletion-depth totals:", checks)
print("Distinct gamma polynomials:", len(certs))
print("Excess gamma-root multiplicity -> number of cyclic orbits:", sorted(gamma_repeats.items()))
print("Multiplicity at x=-1 -> number of cyclic orbits:", sorted(minus_one.items()))
print("Failures:", len(failures), failures[:5])
print("Full PG dual: rank", 31-ranks[31][0], "gamma low to high:", full_g)
print("Full PG dual: (square-free degree, multiplicity, V(-infinity), V(0)):", certify(full_g), flush=True)

def direct(s):
    # Independent route: ordinary dual rank -> actual flats -> interval
    # Mobius -> sign-twisted reversed chi -> reduced kernel -> top column.
    dualrank = {}
    f = s
    rs = rank(s)
    while True:
        dualrank[f] = f.bit_count() - rs + rank(s ^ f)
        if not f:
            break
        f = (f-1) & s
    flats = sorted((f for f, r in dualrank.items()
                    if all(dualrank[f | bit[p]] > r for p in columns(s ^ f))),
                   key=lambda f: (dualrank[f], f))
    n = len(flats)
    low = [[i for i in range(j+1) if flats[i] & flats[j] == flats[i]]
           for j in range(n)]
    hs = [None]*n
    hs[-1] = (1,)
    for i in reversed(range(n-1)):
        mu = [0]*n
        mu[i] = 1
        ri = dualrank[flats[i]]
        h = [0]*(dualrank[s]-ri)
        for j in range(i+1, n):
            if flats[i] & flats[j] != flats[i]:
                continue
            mu[j] = -sum(mu[a] for a in low[j][:-1])
            d = dualrank[flats[j]]-ri
            kappa = [0]*(d+1)
            for a in low[j]:
                if mu[a]:
                    kappa[dualrank[flats[a]]-ri] += (-1)**d * mu[a]
            assert not sum(kappa)
            q = 0
            for b in range(d):
                q -= kappa[b]
                for z, c in enumerate(hs[j]):
                    h[b+z] += q*c
        hs[i] = tuple(h)
    return hs[0], n

sample = next(i for i, s in enumerate(levels[10]) if cyclic[10][i] and ranks[10][i] == 5)
cases = [(k, i) for k in range(9) for i in range(len(levels[k]))] + [(10, sample)]
for k, i in cases:
    hd, n = direct(levels[k][i])
    assert hd == H[k][i], (k, list(columns(levels[k][i])), hd, H[k][i])
print("Literal-definition independent checks:", len(cases))
print("Last direct dual sample: S, #flats, H* low to high:", list(columns(levels[10][sample])), n, hd)
print("Elapsed seconds:", round(monotonic()-start, 2))
```
