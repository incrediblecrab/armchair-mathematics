```python
from functools import lru_cache
from fractions import Fraction
from time import monotonic

start = monotonic()
B = 54
M = 1 << B
V = 1509949472 << (B - 46)  # U = V/M

# P[j] and Q[j] are the matching polynomials of branch j and j minus
# its root. Entry i is the coefficient of x^(order-2i).
size, children, P, Q = [], [], [], []
by_size, forests = [[]], [[()]]

def mul(a, b):
    if len(a) == 1:
        return b
    if len(b) == 1:
        return a
    c = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i+j] += u*v
    return tuple(c)

def root_polys(kids):
    prefix = [(1,)]
    for j in kids:
        prefix.append(mul(prefix[-1], P[j]))
    q = prefix[-1]
    p = list(q)
    suffix = (1,)
    for i in range(len(kids)-1, -1, -1):
        j = kids[i]
        h = mul(mul(prefix[i], suffix), Q[j])
        if len(p) < len(h)+1:
            p.extend([0]*(len(h)+1-len(p)))
        for d, v in enumerate(h, 1):
            p[d] -= v
        suffix = mul(suffix, P[j])
    return tuple(p), q

for s in range(1, 14):
    ids = []
    for kids in forests[s-1]:
        ids.append(len(size))
        p, q = root_polys(kids)
        size.append(s)
        children.append(kids)
        P.append(p)
        Q.append(q)
    by_size.append(ids)
    forests.append([(j,)+f
                    for d in range(1, s+1) for j in by_size[d]
                    for f in forests[s-d] if not f or f[0] <= j])

def horner(c, x):
    v = c[0]
    for a in c[1:]:
        v = v*x + a
    return v

@lru_cache(maxsize=10000)
def derivatives(p, b):
    c = tuple(a << (2*b*i) for i, a in enumerate(p))
    ds = [c]
    while len(c) > 1:
        d = len(c)-1
        c = tuple(a*(d-i) for i, a in enumerate(c[:-1]))
        ds.append(c)
    return tuple(ds)

def variations(ds, y):
    # All roots are real. Descartes applied after translation is exact;
    # zero coefficients are skipped, so this counts STRICTLY above.
    last = changes = 0
    for d in ds:
        v = horner(d, y)
        if v:
            sign = 1 if v > 0 else -1
            changes += bool(last and last != sign)
            last = sign
    return changes

@lru_cache(None)
def radius_upper(p):
    ds = derivatives(p, B)
    lo, hi = 0, 4*M  # radius^2 <= 12
    while hi-lo > 1:
        t = (lo+hi)//2
        if all(horner(d, t*t) > 0 for d in ds):
            hi = t
        else:
            lo = t
    return hi

X = [radius_upper(p) for p in P]
order = sorted(range(len(size)), key=lambda j: (X[j], j))
rank = [0]*len(size)
for r, j in enumerate(order):
    rank[j] = r

# A radius upper endpoint is strict, including for the singleton.
# Its predecessor is a non-strict lower endpoint.
@lru_cache(maxsize=8192)
def dyadic(t):
    k = min(B, (t & -t).bit_length()-1)
    a = t >> k
    return a, B-k, a*a

def scaled_det(p, n, a, b, y):
    v = 1
    for i in range(1, len(p)):
        v = v*y + (p[i] << (2*b*i))
    return v * a**(n-2*(len(p)-1))

def response_fraction(j, t):
    a, b, y = dyadic(t)
    den = scaled_det(P[j], size[j], a, b, y)
    num = scaled_det(Q[j], size[j]-1, a, b, y) << (B+b)
    return num, den  # response in units 1/M

@lru_cache(maxsize=160000)
def branch_info(j, t):
    a, b, y = dyadic(t)
    num, den = response_fraction(j, t)
    neg = 0 if t >= X[j] else variations(derivatives(P[j], b), y)
    return num//den, neg

def schur_sign(kids, t, floor_sum):
    d = t-floor_sum
    if d < 0:
        return -1
    if d >= len(kids):
        return 1
    v = Fraction(t) - sum(Fraction(*response_fraction(j, t)) for j in kids)
    return (v > 0) - (v < 0)

def inertia(kids, t):
    # A noninteger rational cannot be an adjacency eigenvalue, including
    # for any eliminated branch; no zero-pivot convention is needed.
    assert t > 0 and t % M
    f = n = 0
    for j in kids:
        a, b = branch_info(j, t)
        f += a
        n += b
    return n + (schur_sign(kids, t, f) < 0)

indexed = [[(f, f[0] if f else -1, max((rank[j] for j in f), default=-1))
            for f in fs] for fs in forests]

def completions(weight, cap, r):
    if weight <= 13:
        for f, first, top in indexed[weight]:
            if first <= cap and top <= r:
                yield f
        return
    for s in range(1, min(weight, size[cap])+1):
        for j in by_size[s]:
            if j > cap:
                break
            if rank[j] <= r:
                for f in completions(weight-s, j, r):
                    yield (j,)+f

# Assign each multiset to its last branch in (radius upper bound, ID)
# order. Unbounded-knapsack coefficients count its possible completions.
dp = [1]+[0]*26
total = bulk = individual = expanded = 0
survivors = []
for r, j in enumerate(order):
    s = size[j]
    for w in range(s, 27):
        dp[w] += dp[w-s]
    count = dp[26-s]
    total += count
    if not count:
        continue
    z = X[j]+V
    hj = branch_info(j, z)[0]
    # Every remaining branch contributes at least 1/(z/M), by the
    # nonnegative walk expansion. This screens entire multiset blocks.
    min_other = (26-s+12)//13
    if hj + min_other*((M*M)//z) > z:
        bulk += count
        continue
    seen = 0
    for f in completions(26-s, len(size)-1, r):
        seen += 1
        fs = hj + sum(branch_info(i, z)[0] for i in f)
        if fs > z or schur_sign((j,)+f, z, fs) < 0:
            individual += 1
        else:
            survivors.append((j, f))
    assert seen == count, (j, seen, count)
    expanded += seen

assert total == dp[26] == 751065460
assert total == bulk + individual + len(survivors)
print("rooted counts by size:", [len(a) for a in by_size[1:]])
print("total, bulk-Schur excluded, individually expanded, individual-Schur excluded, survivors:",
      total, bulk, expanded, individual, len(survivors), flush=True)

lookup = {f:j for j,f in enumerate(children)}
comets = []
for k in range(13):
    ell = 27-2*k
    h = lookup[(0,)*k]
    for _ in range((ell-3)//2):
        h = lookup[(h,)]
    comets.append((h,h))

def fine_at(p, b):
    ds = derivatives(p, b)
    unit = 1 << b
    def above(t):
        return variations(ds, t*t)
    boxes = []
    for index in (1, 2):
        lo, hi = 0, 6*unit
        assert above(lo) >= index and above(hi) == 0
        while hi-lo > 1:
            mid = (lo+hi)//2
            if above(mid) >= index:
                lo = mid
            else:
                hi = mid
        boxes.append((lo, hi+1))
    (l1,h1),(l2,h2) = boxes
    counts = tuple(above(t) for t in (l2,h2,l1,h1))
    if counts[1:] != (1,1,0) or counts[0] < 2:
        return None
    if counts[0] > 2:
        import sympy as sp
        y = sp.Symbol("y")
        sq = sp.Poly.from_list(list(p), y, domain=sp.ZZ).sqf_part()
        sd = derivatives(tuple(map(int, sq.all_coeffs())), b)
        if variations(sd,l2*l2)-variations(sd,h2*h2) != 1:
            return None
    return b, (l2,h2), (l1,h1), (l1-h2,h1-l2), counts

@lru_cache(maxsize=4096)
def fine(p):
    for b in (80, 112, 160, 240):
        cert = fine_at(p, b)
        if cert is not None:
            v = 1509949472 << (b-46)
            a, z = cert[3]
            if z < v or a > v:
                return cert
    raise ArithmeticError(("cutoff unresolved", p))

def edges(kids):
    out = []
    def visit(parent, f):
        for j in f:
            v = len(out)+1
            out.append((parent,v))
            visit(v, children[j])
    visit(0,kids)
    assert len(out) == 26
    return out

# For a first-screen survivor R is in ((X[j]-1)/M,(X[j]+V+1)/M).
# If the lower-shift inertia is one, this already isolates R. Find a
# shift with inertia two to isolate lambda_2 as well. Fine isolation
# handles close roots and any repeated second root.
coarse = refined = 0
below = []
fine_examples = []
for j, f in survivors:
    kids = (j,)+f
    t = X[j]-V-2
    if t % M == 0:
        t -= 1
    if t > 0 and inertia(kids,t) == 1:
        lo, hi = 0, 4*M
        found = False
        for _ in range(22):
            mid = (lo+hi)//2
            if mid % M == 0:
                mid += min(M//16, (hi-mid)//2)
            n = inertia(kids,mid)
            if n == 2:
                assert mid < t and X[j]-1-t > V
                found = True
                break
            if n > 2:
                lo = mid
            else:
                hi = mid
        if found:
            coarse += 1
            continue
    p,_ = root_polys(kids)
    cert = fine(p)
    refined += 1
    ks = [k for k,c in enumerate(comets) if tuple(sorted(kids)) == c]
    if len(fine_examples) < 8:
        fine_examples.append((ks, cert))
    if cert[3][1] < (1509949472 << (cert[0]-46)):
        below.append((ks, kids, cert))

assert coarse + refined == len(survivors)
print("survivors with coarse exact isolations, with fine isolations, below U:",
      coarse, refined, len(below))
print("fine examples (comet k list; bits, lambda2 box, lambda1 box, gap box, inertia counts):",
      fine_examples)
for ks, kids, cert in below:
    print("BELOW U: comet k list", ks, "certificate", cert, "edges", edges(kids))
    if not ks:
        bounds = [fine(root_polys(c)[0]) for c in comets]
        rival_upper = Fraction(cert[3][1], 1 << cert[0])
        comet_lowers = [Fraction(c[3][0], 1 << c[0]) for c in bounds]
        print("all 13 comet lower bounds:", comet_lowers)
        print("strict counterexample to conjecture:", all(rival_upper < a for a in comet_lowers))
print("hypothesis verified:", len(below) == 1 and below[0][0] == [5],
      "elapsed seconds:", round(monotonic()-start, 2))
```
