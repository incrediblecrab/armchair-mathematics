```python
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import accumulate, permutations, product
from math import comb
from sympy import ZZ
from sympy.polys.rings import ring

R, q, t = ring("q,t", ZZ)
one, zero = R.one, R.zero
L = (6, 5, 4, 1, 0)
targets = [(4, 4, 3, 3, 2), (5, 4, 3, 2, 2)]
r, n = len(L), sum(L)
delta = tuple(reversed(range(r)))

def dominates(a, b):
    return all(x >= y for x, y in zip(accumulate(a), accumulate(b)))

def parts(n, cap, slots):
    if slots == 0:
        if n == 0:
            yield ()
        return
    for v in range(min(n, cap), -1, -1):
        if n-v <= v*(slots-1):
            for tail in parts(n-v, v, slots-1):
                yield (v,) + tail

interval = [p for p in parts(n, L[0], r)
            if dominates(L, p) and any(dominates(p, m) for m in targets)]
print("Dominance interval sizes:", [sum(dominates(p, m) for p in interval)
                                    for m in targets], flush=True)

qt = [[q**a * t**b for b in range(r)] for a in range(L[0]+1)]
def eigen(p):
    return sum((qt[a][b] for a, b in zip(p, delta)), zero)

hook = one
for i, v in enumerate(L):
    for j in range(1, v+1):
        hook *= 1 - q**(v-j)*t**(1+sum(w >= j for w in L[i+1:]))

# After multiplication by the Vandermonde, extract x^(p+delta)
# from the first Macdonald difference-operator eigen-equation.
perms = [(u, (-1)**sum(u[i] < u[j] for i in range(r) for j in range(i+1,r)))
         for u in permutations(delta)]
E = eigen(L)
mon = {L: hook}
for p in interval[1:]:
    row = {}
    for u, sign in perms:
        a = tuple(p[i]+delta[i]-u[i] for i in range(r))
        v = tuple(sorted(a, reverse=True))
        if v in mon:
            term = sum((qt[x][b] for x, b in zip(a, u)), zero) - E
            row[v] = row.get(v, zero) + sign*term
    rhs = sum((mon[v]*f for v, f in row.items() if f), zero)
    mon[p] = rhs.exquo(E-eigen(p))

# Hall-Littlewood monomial matrix by horizontal-strip branching.
def trim(p):
    return tuple(x for x in p if x)

@cache
def strips(shape, size):
    out = []
    for a in product(*(range(lo, hi+1)
                       for hi, lo in zip(shape, shape[1:]+(0,)))):
        if sum(shape)-sum(a) != size:
            continue
        a = trim(a)
        psi = one
        for j in set(a):
            if a.count(j) == shape.count(j)+1:
                psi *= 1-t**a.count(j)
        out.append((a, psi))
    return out

@cache
def hl(shape, weight):
    if shape == weight:
        return one
    if not weight or len(shape) > len(weight) or not dominates(shape, weight):
        return zero
    return sum((psi*hl(a, weight[:-1]) for a, psi in strips(shape, weight[-1])), zero)

A = {}
for p in interval:
    A[p] = mon[p] - sum((f*hl(trim(v), trim(p))
                          for v, f in A.items() if dominates(v, p)), zero)

# Independent conversion: [z^mu] J(z) prod_{i<j}(1-z_j/z_i)/(1-t*z_j/z_i).
def constant_term(m):
    limits = tuple(x-y for x, y in zip(accumulate(L), accumulate(m)))[:-1]
    weights = {(0,)*(r-1): one}
    for i in range(r):
        for j in range(i+1, r):
            nxt = weights.copy()
            for g, w in weights.items():
                key = list(g)
                for e in range(1, 1+min(limits[b]-g[b] for b in range(i,j))):
                    for b in range(i,j):
                        key[b] += 1
                    h = tuple(key)
                    nxt[h] = nxt.get(h, zero) + w*(t-1)*t**(e-1)
            weights = nxt
    ans = zero
    for v, f in mon.items():
        if dominates(v, m):
            w = zero
            for a in set(permutations(v)):
                g = tuple(accumulate(x-y for x, y in zip(a, m)))[:-1]
                w += weights.get(g, zero)
            ans += w*f
    return ans

def exact_division(terms, k):
    v = [0]*(1+max(k*i+j for i,j,c in terms))
    for i,j,c in terms:
        v[k*i+j] += c
    for _ in range(n):
        v = list(accumulate(v))
        assert v.pop() == 0, ("nonzero remainder", k)
    while v and v[-1] == 0:
        v.pop()
    return v

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return out

checkpoint_count = 0
for m in targets:
    independent = constant_term(m)
    assert independent == A[m], ("basis conversions disagree", m)
    terms = sorted((i, j, int(c)) for (i,j), c in A[m].items())
    N, M = max(i for i,j,c in terms), max(j for i,j,c in terms)
    nm = sum(i*v for i,v in enumerate(m))
    print("\ntarget", m, "bidegree", (N,M), "nonzero", len(terms),
          "negative raw", sum(c < 0 for i,j,c in terms),
          "sha256(sorted triples repr)", sha256(repr(terms).encode()).hexdigest(),
          flush=True)

    # The additional 16 specializations supply all chamber interpolation nodes.
    polys = {k:exact_division(terms, k) for k in range(1,M+n+1)}
    finite = Counter()
    bottoms = set()
    for k, v in polys.items():
        D = len(v)-1
        assert D == N*k+nm and v[D] == 1
        lo = next(i for i,x in enumerate(v) if x)
        if k <= M:
            bottoms.add((lo//k,lo%k))
            finite["positive"] += sum(x > 0 for x in v)
            finite["holes"] += v[lo:].count(0)
            finite["negative"] += sum(x < 0 for x in v)
            finite["positive at deficit >= 2k"] += sum(x > 0 for x in v[:D-2*k+1])
        if k in (2,3,5,M):
            print("k, support endpoints, coeff at D-2k:",
                  k, (lo,D), (D-2*k,v[D-2*k]))
        if k in (2,3,5):
            checkpoint_count += sum(x > 0 for x in v)
        if min(v) < 0:
            d = next(d for d,x in enumerate(v) if x < 0)
            z = sum(int(c)*comb(d-k*i-j+15,15)
                    for (i,j),c in independent.items() if k*i+j <= d)
            assert z == v[d]
            print("VERIFIED COUNTEREXAMPLE:", L, m, k, d, z, flush=True)
    print("k=1..M:", dict(finite), "observed divmod(lowest degree,k):", sorted(bottoms))

    def coeff(k,d):
        v = polys[k]
        return v[d] if d < len(v) else 0

    signs = Counter()
    first_bad = []
    def record(z, location):
        signs["positive" if z>0 else "negative" if z<0 else "zero"] += 1
        if z < 0 and len(first_bad) < 3:
            first_bad.append((location,z))

    # For k>M the binomial-sum formula has a fixed active set in each
    # chamber. Its total degree is at most 15, so these differences suffice.
    for h in range(N+1):
        for s in range(M):
            vals = [coeff(k,h*k+s) for k in range(M+1,M+n+1)]
            for a,z in enumerate(differences(vals)):
                record(z,(h,s,a))
        # s=M+x, k=M+1+x+y. Take x differences first, then y.
        rows = [differences([coeff(M+1+x+y, h*(M+1+x+y)+M+x)
                             for x in range(n-y)]) for y in range(n)]
        for a in range(n):
            for b,z in enumerate(differences([row[a] for row in rows[:n-a]])):
                record(z,(h,"s>=M",a,b))
    print("Newton coefficients:", dict(signs), "first inconclusive entries:", first_bad,
          flush=True)

print("Positive coefficients at the three previous checkpoints:", checkpoint_count,
      "(research log: 709)")
```
