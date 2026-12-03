```python
from collections import Counter
from functools import cache, lru_cache
from itertools import combinations
from math import prod
from pathlib import Path
import importlib.util
import pickle
import tempfile
import time
import sympy as sp

start = time.monotonic()
work = Path(tempfile.mkdtemp(prefix="nicol-octic-", dir=".")).resolve()
print("work:", work, "python-flint:", importlib.util.find_spec("flint") is not None, flush=True)

@cache
def factors(n):
    return tuple((int(p), int(a)) for p, a in sp.factorint(n).items())

@cache
def phi(n):
    return prod((p-1)*p**(a-1) for p, a in factors(n))

def indices(T):
    # h(1)=2. Adjoining a new prime multiplies h by (p-1)/2;
    # raising its exponent multiplies h by p. Process 2 first.
    primes = list(sp.primerange(2, 2*T+2))
    ans = set()
    def visit(n, D, w, first):
        for i in range(first, len(primes)):
            p = primes[i]
            j, d = n*p, D*(p-1)
            if 2*d >= T*(1 << (w+1)):
                break
            while 2*d < T*(1 << (w+1)):
                ans.add(j)
                visit(j, d, w+1, i+1)
                j, d = j*p, d*p
    visit(1, 1, 0, 0)
    return ans

small, wide = indices(194), indices(420)
extra = set()
for m in wide:
    for p, a in factors(m):
        n = m
        for _ in range(a):
            n //= p
            if n > 1 and not (m in small and n in small):
                extra.add((n, m))
J = small | {j for pair in extra for j in pair}
print("index sets (<194, <420), extra ratio pairs, max index and totient:",
      len(small), len(wide), len(extra), max(J), max(map(phi, J)), flush=True)

@cache
def mobius_terms(n):
    terms = [(n, 1)]
    for p, _ in factors(n):
        terms += [(d//p, -s) for d, s in terms]
    return tuple(terms)

@cache
def coeff(n):
    if n == 1:
        return (-1, 1)
    D = phi(n)
    v = [1] + [0]*D
    for d, s in mobius_terms(n):
        if s == 1:
            for i in range(D, d-1, -1):
                v[i] -= v[i-d]
        else:
            for i in range(d, D+1):
                v[i] += v[i-d]
    assert v[-1] == v[0] == 1 and v == v[::-1]
    return tuple(v)

@cache
def at2(n):
    ts = mobius_terms(n)
    a = prod((1 << d)-1 for d, s in ts if s == 1)
    b = prod((1 << d)-1 for d, s in ts if s == -1)
    q, r = divmod(a, b)
    assert r == 0
    return q

K = (1, 2, 3, 4, 6)
def node_values(v):
    out = [(sum(v), 0), (sum(v[::2])-sum(v[1::2]), 0)]
    for k, t in ((3, -1), (4, 0), (6, 1)):
        a, b, A, B = 1, 0, 0, 0
        for r in range(k):
            c = sum(v[r::k])
            A, B = A+c*a, B+c*b
            a, b = -b, a+t*b
        out.append((A, B))
    return tuple(out)

V = {j: node_values(coeff(j)) for j in J}
neg = {j: tuple((-a,-b) for a,b in v) for j,v in V.items()}
bad = {}
for j, v in V.items():
    norms = [abs(v[0][0]), abs(v[1][0])]
    norms += [a*a+t*a*b+b*b for (a,b),t in zip(v[2:], (-1,0,1))]
    bad[j] = sum((u != 1) << i for i,u in enumerate(norms))
    assert at2(j) == sum(c << i for i,c in enumerate(coeff(j)))

@cache
def other_divs(delta):
    return tuple(int(d) for d in sp.divisors(delta) if d not in K)

@lru_cache(maxsize=40000)
def projection(j, d):
    # In Z[x]/(x^d-1), multiply by product_{p|d}(1-x^(d/p)).
    # This kills every nonprimitive d-th root and no primitive one.
    v = coeff(j)
    a = [sum(v[i::d]) for i in range(d)]
    for p, _ in factors(d):
        t = d//p
        a = [u-b for u,b in zip(a, a[-t:]+a[:-t])]
    return tuple(a)

rows = []
profile = Counter()
cyclo = Counter()
pooled = {}
def test(n, m, kind):
    delta = abs(phi(n)-phi(m))
    if not delta:
        return
    van = 0
    for i, (a, b) in enumerate(zip(V[n], neg[m])):
        if a == b:
            van |= 1 << i
    exc = bad[n] | bad[m] | van
    if exc.bit_count() < 2:
        return
    ds = [k for i,k in enumerate(K) if (van >> i) & 1]
    assert all(delta % k == 0 for k in ds)
    s2 = at2(n) + at2(m)
    for d in other_divs(delta):
        # Integer evaluation is only a rejection filter. Confirm inclusion
        # by an exact characteristic-zero test at all primitive d-th roots.
        if s2 % at2(d) == 0:
            a, b = projection(n,d), projection(m,d)
            if all(u == -v for u,v in zip(a,b)):
                ds.append(d)
    C = tuple(sorted(ds))
    C = pooled.setdefault(C, C)
    rows.append((n,m,kind,exc,van,C))
    profile[kind,exc.bit_count(),bool(van)] += 1
    cyclo[len(C)] += 1

for n, m in combinations(sorted(small), 2):
    test(n, m, 0)
for n, m in sorted(extra):
    test(n, m, 1)

# Each C is the list of indices in gcd(S,x^delta-1), computed over Q:
# x^delta-1 is squarefree, so no multiplicities are omitted.
with (work/"pairs.pkl").open("xb") as f:
    pickle.dump((rows, {j:coeff(j) for j in J},
                 {d:coeff(d) for C in pooled for d in C}), f, protocol=5)
print("eligible pairs:", len(rows), "profile (extra-set, exceptions, has zero):",
      sorted(profile.items()))
print("number of cyclotomic factors:", sorted(cyclo.items()),
      "distinct cyclotomic parts:", len(pooled))
print("data:", work/"pairs.pkl", "elapsed seconds:", round(time.monotonic()-start, 2))
```
