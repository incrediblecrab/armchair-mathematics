```python
from itertools import product
from collections import defaultdict
from functools import lru_cache
from math import prod
import sympy as sp

x = sp.Symbol("x")

@lru_cache(None)
def primes(t):
    return tuple(map(int, sp.primerange(2, t + 1)))

@lru_cache(None)
def rad(t):
    return prod(map(int, sp.factorint(t)))

def remainder(f, h):
    v = list(f)
    for i in range(len(v) - 1, len(h) - 2, -1):
        for j in range(len(h) - 1):
            v[i - len(h) + 1 + j] -= v[i] * h[j]
    return v[:len(h) - 1]

def lift(f, e, k):
    h = [0] * e + [1]
    for j in range(1, k):
        lifts = []
        for bits in product(range(2), repeat=e):
            t = [h[i] + (bits[i] << j) for i in range(e)] + [1]
            if all(c % (2 << j) == 0 for c in remainder(f, t)):
                lifts.append(t)
        assert len(lifts) == 1
        h = lifts[0]
    return h

def ring_data(f, e, k):
    h = lift(f, e, k)
    M, N = 1 << k, e * k
    one = (1,) + (0,) * (e-1)
    zero = (0,) * e

    def mul(u, v):
        t = [0] * (2*e-1)
        for i, c in enumerate(u):
            for j, d in enumerate(v):
                t[i+j] += c*d
        return tuple(c % M for c in remainder(t, h))

    z = ((-h[0]) % M,) if e == 1 else (0, 1) + (0,) * (e-2)
    zp = [one]
    for _ in range(N):
        zp.append(mul(zp[-1], z))
    assert zp[-1] == zero
    minus, inv = {}, {}
    for j in range(N-1, 0, -1):
        minus[j] = tuple((u-v) % M for u, v in zip(one, zp[j]))
        plus = tuple((u+v) % M for u, v in zip(one, zp[j]))
        inv[j] = mul(plus, inv.get(2*j, one))
        assert mul(minus[j], inv[j]) == one

    def value(L, r, sign):
        terms = [(1, sign)]
        for p in primes((N-1)//L):
            if r % p == 0:
                terms += [(d*p, -s) for d,s in terms if L*d*p < N]
        u = one
        for d, s in terms:
            u = mul(u, (minus if s == 1 else inv)[L*d])
        return u
    return one, value

# A state (L,r,s) records n/rad(n), the product of its visible primes,
# and mu(rad(n)). None represents all L >= N, whose residue is 1.
def extensions(old, oldN, N):
    if old is None:
        yield None
        seeds = ((L, 1, s) for L in range(max(1,oldN), N) for s in (1,-1))
    else:
        seeds = (old,)
    for L, r, s in seeds:
        cut = (N-1)//L
        new = [p for p in primes(cut) if p > (oldN-1)//L]
        mandatory = prod(p for p in new if L % p == 0)
        choices = [r * mandatory]
        for p in new:
            if L % p:
                choices += [v*p for v in choices]
        for v in choices:
            yield L, v, s

@lru_cache(None)
def phi(n):
    return sp.Poly(sp.cyclotomic_poly(n,x), x, domain=sp.ZZ)

def representatives(t, N):
    if t is None:
        return []
    L,r,s = t
    b = L*int(sp.ilcm(r,rad(L)))
    cut = (N-1)//L
    q = int(sp.nextprime(cut))
    while b % q == 0:
        q = int(sp.nextprime(q))
    # Also test the core without an unseen prime, even if its sign is
    # reversed: simultaneously inverting two opposite units preserves opposition.
    return [n for n in (b,b*q) if 1 < n <= 1200]

def run(a,b):
    f = [2,-a,b,a,1]
    F = sp.Poly.from_list(f[::-1], gens=x, domain=sp.ZZ)
    e = next(i for i,c in enumerate(f) if c & 1)
    prev, oldN = [None], 0
    history = []
    for k in (4,8,12,16,20,24,28,32):
        N, M = e*k, 1 << k
        one, value = ring_data(f,e,k)
        groups = defaultdict(list)
        for t in prev:
            for u in extensions(t,oldN,N):
                groups[one if u is None else value(*u)].append(u)
        if oldN == 0:
            h = lift(f,e,k)
            for n in range(2,32):
                P = phi(n)
                r = rad(n)
                L = n//r
                v = one if L >= N else value(L,prod(p for p in primes((N-1)//L) if r%p==0),int(sp.mobius(r)))
                coeff = list(map(int,P.all_coeffs()[::-1])) + [0]*e
                assert v == tuple(c%M for c in remainder(coeff,h))
        pairs = [(v,w) for v in groups
                 if (w := tuple((-c)%M for c in v)) in groups and v <= w]
        prev = [t for v in {w for pair in pairs for w in pair} for t in groups[v]]
        history.append((k,len(groups),len(pairs),len(prev)))
        oldN = N
        if not prev or len(prev)>8000:
            break
    print("b,a,e =",b,a,e,"; (k, residues after prior pruning, opposite pairs, surviving masks) =",history)
    if pairs:
        print("terminal N =",N,"; mask pairs (first 12 per side):",
              [(groups[v][:12],groups[w][:12]) for v,w in pairs[:15]])
    viable = set()
    for v,w in pairs:
        ns = {n for t in groups[v] for n in representatives(t,N)}
        ms = {m for t in groups[w] for m in representatives(t,N)}
        viable.update(tuple(sorted((n,m))) for n in ns for m in ms if n != m)
    hits = []
    for n,m in sorted(viable):
        gap = abs(int(sp.totient(n))-int(sp.totient(m)))
        if not gap:
            continue
        S = phi(n)+phi(m)
        if S.rem(F).is_zero:
            C = S.gcd(sp.Poly(x**gap-1,x,domain=sp.ZZ))
            Q = S.exquo(C).exquo(F)
            hits.append((n,m,gap,C.as_expr(),Q.as_expr(),F.is_irreducible))
    print("representative pairs tested before degree filter:",len(viable),
          "; exact unequal-degree hits (n,m,g,C,remaining quotient,F irreducible):",hits,flush=True)

for b, bound in ((-2,1),(-1,2)):
    for a in range(-bound,bound+1):
        run(a,b)
```
