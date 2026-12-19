```python
from collections import Counter
from hashlib import sha256
from itertools import product
from math import comb, prod
import warnings
import numpy as np
import sympy as sp
from sympy.utilities.exceptions import SymPyDeprecationWarning

warnings.filterwarnings("ignore", category=SymPyDeprecationWarning)
N = 100000
x = sp.Symbol("x")
catalogue = []
counts = Counter()
for a, b, c in product(range(-4, 5), range(-8, 9), range(-4, 5)):
    f = sp.Poly.from_list([1, a, b, c, 1], x, domain=sp.ZZ)
    counts["box"] += 1
    if not f.is_irreducible:
        continue
    counts["irreducible"] += 1
    if f.count_roots(-sp.oo, sp.oo):
        continue
    counts["no_real_roots"] += 1
    if not f.is_cyclotomic:
        catalogue.append((a, b, c, f))
print("catalogue", dict(counts), "survivors", len(catalogue), flush=True)

phi = np.arange(N + 1, dtype=np.int64)
factors = [[] for _ in range(N + 1)]
for q in sp.primerange(2, N + 1):
    phi[q::q] -= phi[q::q] // q
    for n in range(q, N + 1, q):
        factors[n].append(q)
pairs = comb(N - 2, 2) - sum(comb(t, 2) for t in Counter(phi[3:]).values())
print("unordered unequal-totient pairs per quartic", pairs, flush=True)

def mobius_indices(n):
    ds = [n]
    for q in factors[n]:
        ds += [d // q for d in ds]
    return ds

groups = []
for w in range(1 + max(map(len, factors))):
    ns = np.array([n for n in range(1, N + 1) if len(factors[n]) == w])
    ds = np.array([mobius_indices(int(n)) for n in ns], dtype=np.int32)
    groups.append((ns, ds))

prime_pool = list(sp.primerange(10**9, 10**9 + 5000))
def witnesses(f):
    for p in prime_pool:
        roots = sorted((-int(g.nth(0))) % p
                       for g, _ in f.set_modulus(p).factor_list()[1]
                       if g.degree() == 1)
        for r in roots:
            order = int(sp.n_order(r, p))
            if order > N:
                assert int(f.eval(r)) % p == 0
                yield p, r, order
                break  # next witness must use a different prime

def all_values(p, r):
    # All products of two field residues fit in signed int64.
    assert (p - 1)**2 < 2**63
    size = 1 << N.bit_length()
    z = np.empty(size, dtype=np.int64)
    z[0] = 1
    h, step = 1, r
    while h < size:
        z[h:2*h] = z[:h] * step % p
        step = step * step % p
        h *= 2
    z[1:N+1] -= 1
    z[N+1:] = 1
    assert np.all(z)
    # Product tree gives all inverses with one scalar field inversion.
    tree = [z]
    while len(tree[-1]) > 1:
        v = tree[-1]
        tree.append(v[::2] * v[1::2] % p)
    inv = np.array([pow(int(tree[-1][0]), -1, p)], dtype=np.int64)
    for v in reversed(tree[:-1]):
        nxt = np.empty_like(v)
        nxt[::2] = inv * v[1::2] % p
        nxt[1::2] = inv * v[::2] % p
        inv = nxt
    out = np.zeros(N + 1, dtype=np.int64)
    for ns, ds in groups:
        v = z[ds[:, 0]]
        for k in range(1, ds.shape[1]):
            base = inv if k.bit_count() % 2 else z
            v = v * base[ds[:, k]] % p
        out[ns] = v
    for k in (1, 2, 105, 30030, 65536, 99991, N):
        assert prod(int(out[d]) for d in sp.divisors(k)) % p == pow(r, k, p) - 1
    return out

def first_hits(v, p):
    ids = np.argsort(v[3:], kind="stable") + 3
    s = v[ids]
    cut = int(s.searchsorted(p // 2, side="right"))
    targets = p - s[:cut][::-1]
    left = s.searchsorted(targets)
    match = (left < len(s)) & (s[np.minimum(left, len(s)-1)] == targets)
    for k in np.flatnonzero(match):
        n = int(ids[cut - 1 - k])
        j = int(left[k])
        while j < len(s) and s[j] == targets[k]:
            m = int(ids[j])
            if phi[n] != phi[m]:
                yield min(n, m), max(n, m)
            j += 1

def single_value(n, p, r):
    num = den = 1
    for k, d in enumerate(mobius_indices(n)):
        t = pow(r, d, p) - 1
        if k.bit_count() % 2:
            den = den * t % p
        else:
            num = num * t % p
    return num * pow(den, -1, p) % p

def exact_hit(a, b, c, n, m):
    # Clear the Mobius denominators in Z[x]/(f). They are nonzero
    # because f is irreducible and non-cyclotomic.
    lower = (1, c, b, a)
    one, X = (1, 0, 0, 0), (0, 1, 0, 0)
    def mul(u, v):
        t = [0] * 7
        for i in range(4):
            for j in range(4):
                t[i+j] += u[i] * v[j]
        for k in (6, 5, 4):
            for j in range(4):
                t[k-4+j] -= t[k] * lower[j]
        return tuple(t[:4])
    def power(d):
        h, v = one, X
        while d:
            if d & 1:
                h = mul(h, v)
            d >>= 1
            if d:
                v = mul(v, v)
        return h
    def fraction(j):
        u = v = one
        for k, d in enumerate(mobius_indices(j)):
            t = power(d)
            t = (t[0]-1, *t[1:])
            if k.bit_count() % 2:
                v = mul(v, t)
            else:
                u = mul(u, t)
        return u, v
    u, v = fraction(n)
    h, g = fraction(m)
    return all(i+j == 0 for i, j in zip(mul(u, g), mul(h, v)))

totals = Counter()
audit = sha256()
sample = None
confirmed = []
for i, (a, b, c, f) in enumerate(catalogue, 1):
    gen = witnesses(f)
    p, r, o = next(gen)
    q, t, u = next(gen)
    v = all_values(p, r)
    hits = sorted(first_hits(v, p))
    twice = 0
    for n, m in hits:
        s1, s2 = single_value(n, q, t), single_value(m, q, t)
        if (s1 + s2) % q:
            if sample is None:
                sample = dict(abc=(a,b,c), nm=(n,m),
                              first=(p,r,o,int(v[n]),int(v[m])),
                              second=(q,t,u,s1,s2))
        else:
            twice += 1
            ok = exact_hit(a, b, c, n, m)
            print("two-prime survivor", (a,b,c,n,m), "exact divisibility", ok, flush=True)
            if ok:
                confirmed.append((a,b,c,n,m))
    totals["first-prime survivors"] += len(hits)
    totals["second-prime survivors"] += twice
    totals["quartics with first-prime survivors"] += bool(hits)
    audit.update(f"{a},{b},{c},{p},{r},{o},{q},{t},{u},{len(hits)},{twice}\n".encode())
    if i % 100 == 0:
        print("completed", i, "of", len(catalogue), dict(totals), flush=True)
print("DONE", dict(totals), "exact hits", confirmed)
print("sample rejected collision", sample)
print("witness/count table SHA-256", audit.hexdigest())
```
