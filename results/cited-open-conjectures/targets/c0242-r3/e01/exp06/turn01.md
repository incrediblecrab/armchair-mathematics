```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
import numpy as np
import sympy as sp

X = sp.Poly(sp.Symbol("X"), sp.Symbol("X"), domain=sp.ZZ)
one = X**0

def rref(s, r):
    for piv in combinations(range(s), r):
        free = [j for j in range(s) if j not in piv]
        rows = []
        for p in piv:
            bits = [1 << j for j in free if j < p]
            rows.append([(1 << p) + sum(b for j, b in enumerate(bits) if z >> j & 1)
                         for z in range(1 << len(bits))])
        for basis in product(*rows):
            yield basis, free

def span(rows):
    v = [0]
    for h in rows:
        v += [b ^ h for b in v]
    return v

offsets = sorted(set(range(1, 97)) |
                 {2**j + t for j in range(7, 14) for t in (-1, 0, 1)})
jobs = defaultdict(list)
stats = defaultdict(Counter)

def register(tag, S, apex=None):
    S = tuple(sorted(S))
    assert S[0] == 0 and len(set(S)) == len(S)
    w = S[-1]
    stats[tag]["templates"] += 1
    for a in offsets:
        if apex is not None and (a + apex + 1) % (1 << (tag[1]-1)):
            continue
        for e in ((0, 1) if tag[0] == "binary" else (0,)):
            stats[tag]["cases"] += 1
            if all(i % 2 == 0 for i in S):
                stats[tag]["one_sign"] += 1
            else:
                jobs[w, a, e].append((tag, S, apex))

for s in range(2, 7):
    for (h, k), _ in rref(s, 2):
        K = [b for b in range(1 << s)
             if not ((h & b).bit_count() % 2 or (k & b).bit_count() % 2)]
        register(("binary", s), K)
        if s == 6 and all(v.bit_count() <= s-4 for v in (h, k, h^k)):
            weights = [(1 << (j+1))-1 for j in range(s)]
            register(("weighted", s),
                     [sum(t for j,t in enumerate(weights) if b >> j & 1) for b in K])

for s in range(3, 7):
    for basis, free in rref(s, 3):
        V = span(basis)
        for t in span([1 << j for j in free]):
            A = [v ^ t for v in V]
            register(("flat", s), [max(A)-d for d in A], max(A))

@lru_cache(None)
def prime_after(start, a, e, w):
    p = int(sp.nextprime(start))
    # Avoid collisions between numerator and denominator factors in the sieve.
    while not (0 < (2*a+e+1) % p < p-2*w):
        p = int(sp.nextprime(p))
    return p

def tables(w, a, e, p):
    x = np.arange(p, dtype=np.int64)
    B = np.ones((w+1, p), dtype=np.int64)
    for i in range(w):
        B[i+1] = B[i] * (x-a-i) % p
    suffix = np.ones(p, dtype=np.int64)
    for i in reversed(range(w)):
        suffix = suffix * (x+a+e+1+i) % p
        B[i] = B[i] * suffix % p
    i = np.arange(w+1, dtype=np.int64)
    t = (2*a+2*i+e) % p
    B = B * (((1-2*(i%2))*t**e) % p)[:, None] % p
    return B, B * ((t*t) % p)[:, None] % p

@lru_cache(None)
def indices(S):
    return np.array(S, dtype=np.intp)

def survives(S, T, U, p):
    ix = indices(S)
    roots = np.flatnonzero(T[ix].sum(axis=0) % p == 0)
    return bool(roots.size and np.any(U[np.ix_(ix, roots)].sum(axis=0) % p == 0))

@lru_cache(None)
def rational_gcd(S, a, e):
    w = S[-1]
    b = prod((X+a+e+1+h for h in range(w)), start=one)
    P = Q = 0*X
    for i in range(w+1):
        if i in S:
            t = 2*a+2*i+e
            v = b.mul_ground((-1)**i * t**e)
            P += v
            Q += v.mul_ground(t*t)
        if i < w:
            b = b.exquo(X+a+e+1+i) * (X-a-i)
    g = P.gcd(Q).primitive()[1]
    assert not g.is_zero
    return g.degree(), tuple(int(r) for r in g.ground_roots() if r.is_Integer)

def normalized_moments(m, a, e, S, count):
    # Divide the full centered moments by (-1)^(m-a) binom(n,m-a).
    ratio = Fraction(1)
    out = [Fraction(0) for _ in range(count)]
    for i in range(S[-1]+1):
        if i in S:
            for j in range(e, count, 2):
                out[j] += 2*(-1)**i * ratio * (2*a+2*i+e)**j
        if i < S[-1]:
            ratio *= Fraction(m-a-i, m+a+e+1+i)
    return out

# Direct check against the paper's uncentered moments at a known deficit-three size.
n, a, S = 9215, 47, (0, 1)
m = n//2
L = [m-a-i for i in S]
support = sorted(L + [n-k for k in L])
raw = [Fraction(sum((-1)**k*comb(n,k)*k**j for k in support), comb(n,L[0]))
       for j in range(4)]
assert raw == [0, 0, 0, 9120]
print("control: n, occupied weights, m_0..m_3 divided by C(n,4560):",
      n, support, list(map(str, raw)), flush=True)

hits = []
for (w, a, e), cases in sorted(jobs.items()):
    pending = cases
    p = max(250, 2*w+5)
    for stage in range(2):
        p = prime_after(p, a, e, w)
        T, U = tables(w, a, e, p)
        keep = []
        for tag, S, apex in pending:
            if survives(S, T, U, p):
                keep.append((tag, S, apex))
            else:
                stats[tag]["mod"+str(stage+1)] += 1
        pending = keep
        if not pending:
            break
    for tag, S, apex in pending:
        deg, roots = rational_gcd(S, a, e)
        stats[tag]["Q_gcd"] += 1
        stats[tag]["nonunit_Q_gcd"] += int(deg > 0)
        for m in roots:
            n = 2*m+e
            if n <= 8192 or m < a+w:
                continue
            if apex is not None and (m-a-apex < 0 or (m-a-apex) % (1 << tag[1])):
                continue
            moments = normalized_moments(m, a, e, S, 2*len(S)+2)
            deficit = next(j for j,v in enumerate(moments) if v)
            assert deficit >= 4
            hits.append((tag, n, m, e, a, S, apex, deficit, str(moments[deficit])))
            print("CERTIFIED HIT:", hits[-1], flush=True)

print("offsets:", offsets)
for tag, c in sorted(stats.items()):
    assert c["cases"] == c["one_sign"]+c["mod1"]+c["mod2"]+c["Q_gcd"]
    print(tag, dict(c))
print("total fixed-template/offset/parity cases:", sum(c["cases"] for c in stats.values()))
print("admissible integer roots:", len(hits))
```
