```python
from collections import Counter, defaultdict
from itertools import product
from math import comb, gcd, isqrt, prod
import numpy as np
import sympy as sp

x = sp.Symbol("x")
Q, V = 1 << 48, 1 << 20
primes = [int(p) for p in sp.primerange(2, 150)]

def ev(f, t):
    v = 0
    for c in f:
        v = v*t+c
    return v

def primitive(f):
    i = next((i for i, t in enumerate(f) if t), len(f))
    if i == len(f):
        return ()
    f = f[i:]
    g = gcd(*f)
    if f[0] < 0:
        g = -g
    return tuple(c//g for c in f)

def pgcd(a, b):
    a, b = primitive(a), primitive(b)
    while b:
        while a and len(a) >= len(b):
            l, u = b[0], a[0]
            a = primitive([l*t-(u*b[i] if i < len(b) else 0)
                           for i, t in enumerate(a)])
        a, b = b, a
    return a

def quotient(f, g):
    assert g[0] == 1
    if len(g) == 1:
        return f
    a = list(f)
    q = []
    for i in range(len(f)-len(g)+1):
        v = a[i]
        q.append(v)
        for j, t in enumerate(g):
            a[i+j] -= v*t
    assert not any(a)
    return tuple(q)

def core(f):
    # F|S implies its squarefree asymmetric core divides S as well.
    h = quotient(f, pgcd(f, f[::-1]))
    d = len(h)-1
    assert d > 0
    return quotient(h, pgcd(h, tuple((d-i)*c for i, c in enumerate(h[:-1]))))

def disks(f):
    d = len(f)-1
    centers = [(round(float(z.real)*Q), round(float(z.imag)*Q))
               for z in np.roots(f)]
    bounds = []
    for k, (a, b) in enumerate(centers):
        u = isqrt(a*a+b*b)
        fr, fi, gr, gi = 1, 0, 0, 0
        for j, t in enumerate(f[1:], 1):
            gr, gi = gr*a-gi*b+fr, gr*b+gi*a+fi
            fr, fi = fr*a-fi*b+t*Q**j, fr*b+fi*a
        for h in (1 << 17, 1 << 14, 1 << 10, 1 << 20):
            L, U = u-h, u+1+h
            R = (U+Q-1)//Q
            B = sum(abs(f[d-i])*comb(i, 2)*R**(i-2) for i in range(2, d+1))
            if abs(fr)+abs(fi)+h*h*Q**(d-2)*B >= h*max(abs(gr), abs(gi)):
                continue
            if any((a-c)**2+(b-e)**2 <= (h+s)**2
                   for c, e, s, _, _ in bounds):
                continue
            if not (U < Q or L > Q):
                continue
            bounds.append((a, b, h, L, U))
            break
        else:
            return None
    return bounds

def cutoff(d, A, H, refined):
    def passes(k):
        bits = k.bit_length() if refined else 1+2*(k-1).bit_length()
        return (10*(A*k-H*V) > 7*d*bits*V and A*k > 2*d*V)
    hi = 1
    while not passes(hi):
        hi *= 2
    lo = 0
    while hi-lo > 1:
        k = (lo+hi)//2
        if passes(k):
            hi = k
        else:
            lo = k
    assert passes(hi)
    return hi-1

def certificate(f, boxes):
    gaps = []
    A = 0
    for _, _, _, L, U in boxes:
        if U < Q:
            gaps.append((Q-U, Q))
        else:
            gaps.append((L-Q, L))
            A += 2*V*(L-Q)//(L+Q)
    assert A > 0
    # For r <= 1-u: sum_{j>=1} -log(1-r^j)
    # = sum_{l>=1} 1/[l*(r^(-l)-1)] < 2/u.
    losses = [(2*v+u-1)//u for u, v in gaps]
    H0 = sum(losses)
    d = len(f)-1
    D0 = D = cutoff(d, A, H0, False)
    while True:
        t, w = 1, 0
        for p in primes:
            if t*(p-1) > D:
                break
            t *= p-1
            w += 1
        else:
            raise ArithmeticError("prime table exhausted")
        # At most 2^w nonzero Mobius exponents. Each order j occurs
        # at most once. (1-r^j)^(-1) <= 1+v/(ju) by Bernoulli.
        H = 0
        for (u, v), inf_loss in zip(gaps, losses):
            s = sum(((v+j*u-1)//(j*u)).bit_length() for j in range(1, (1 << w)+1))
            H += min(inf_loss, (7*s+9)//10)
        # In the exceptional ratio case p|one index, so p-1 <= D.
        Dnew = min(D, cutoff(d, A, H, True))
        if Dnew == D:
            return D, D0, H0, H, A
        D = Dnew

def index_bound(D):
    a = b = 1
    for p in primes:
        if a*p > 2*D*D:
            return D*a//b
        a *= p
        b *= p-1
    raise ArithmeticError("prime table exhausted")

counts = Counter()
owners = defaultdict(list)
for z in product(range(-2, 3), repeat=7):
    f = (1,)+z+(1,)
    counts["constant +1"] += 1
    if f == f[::-1]:
        counts["reciprocal"] += 1
        continue
    # S is strictly positive on R, including the case n=2:
    # for t>=1 each conjugate root pair of Phi_m(-t) contributes
    # t^2+2t Re(zeta)+1 >= t*(2+2 Re(zeta)); hence Phi_m(-t)>=t.
    if min(ev(f, 1), ev(f, -1)) <= 0:
        counts["real zero by sign"] += 1
        continue
    g = core(f)
    if (len(g)-1) % 2 or g[-1] < 0:
        counts["core has real zero by parity/sign"] += 1
        continue
    owners[g].append(f)

certs, failures = {}, []
for g, fs in owners.items():
    boxes = disks(g)
    if boxes is None:
        failures.append(g)
        continue
    if any(b == 0 for _, b, _, _, _ in boxes):
        counts["real zero by Rouche"] += len(fs)
        continue
    # For odd n>1, sum_{j odd} arcsin(r^j) <= arcsin(r)/(1-r^2)
    # < pi/2 at r=7/10. The Mobius product has positive real part.
    # Sign and power substitution covers even indices; powers of 2
    # are binomials and satisfy the same positive-real-part conclusion.
    if any(10*U <= 7*Q for _, _, _, _, U in boxes):
        counts["root in 7/10 disk"] += len(fs)
        continue
    certs[g] = certificate(g, boxes)
    counts["finite search raw F"] += len(fs)

print("octic screening:", dict(counts), "distinct cores before disk tests:", len(owners),
      "finite-search cores:", len(certs), "disk failures:", len(failures), failures[:12], flush=True)
print("initial and refined maximum D:", max(c[1] for c in certs.values()),
      max(c[0] for c in certs.values()), flush=True)
print("refined D histogram (bins of 100):",
      sorted(Counter(100*(c[0]//100) for c in certs.values()).items()), flush=True)

cap = 4096
Dmax = min(cap, max(c[0] for c in certs.values()))
N = index_bound(Dmax)
phi = list(range(N+1))
for p in range(2, N+1):
    if phi[p] == p:
        for j in range(p, N+1, p):
            phi[j] -= phi[j]//p
indices = [n for n in range(2, N+1) if phi[n] <= Dmax]
T = 257
vals = {1: T-1}
for n in indices:
    den = prod(vals[int(j)] for j in sp.divisors(n)[:-1])
    vals[n], rem = divmod(T**n-1, den)
    assert rem == 0
indices.sort(key=lambda n: (phi[n], n))
stats = Counter()
hits = []
for g, (D, _, _, _, _) in certs.items():
    mod = abs(ev(g, T))
    assert mod > 1
    seen = defaultdict(list)
    for n in indices:
        if phi[n] > D:
            break
        stats["(core,index)"] += 1
        v = vals[n] % mod
        for m in seen.get((-v) % mod, ()):
            if phi[m] == phi[n] or phi[n] < 8:
                continue
            stats["evaluation collisions"] += 1
            S = sp.cyclotomic_poly(n, x, polys=True)+sp.cyclotomic_poly(m, x, polys=True)
            if not S.rem(sp.Poly.from_list(g, x, domain=sp.ZZ)).is_zero:
                continue
            stats["exact core hits"] += 1
            for f in owners[g]:
                if S.rem(sp.Poly.from_list(f, x, domain=sp.ZZ)).is_zero:
                    c, facs = S.factor_list()
                    hits.append((m, n, f, c, [(str(P.as_expr()), e, bool(P.is_cyclotomic))
                                               for P, e in facs]))
        seen[v].append(n)
pending = [(g, c) for g, c in certs.items() if c[0] > cap]
print("index endpoint, index count, largest eligible index:", N, len(indices), max(indices))
print("search:", dict(stats), "pending by cap:", len(pending), pending[:12])
print("worst refined certificate (D,D0,H0,H,A; descending core):",
      max((c, g) for g, c in certs.items()))
print("exact octic hits:", hits)
```
