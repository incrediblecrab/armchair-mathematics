```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, factorial
import sympy as sp

# Three overlapping exhaustive sweeps, all by Q H* = R on cyclic complements.
LONG, TWO, THREE = 60, 46, 34
BITS = (factorial(LONG) << LONG).bit_length() + 2
B = 1 << BITS
z = sp.Symbol("z")

def cap(p):
    outside = sum(p[1:])  # peripheral points outside the largest petal
    return max(LONG if outside <= 3 else 0,
               TWO if len(p) <= 2 else 0,
               THREE if len(p) <= 3 else 0) - sum(p)

def parts(n, largest, slots):
    if n == 0:
        yield ()
    elif slots:
        for i in range(min(largest, n), 0, -1):
            for rest in parts(n-i, i, slots-1):
                yield (i,) + rest

def rank(a, p):
    return min(int(a > 0) + sum(p), 1 + min(2, len(p)))

def canon(p):
    return tuple(sorted(filter(None, p), reverse=True))

@cache
def core(a, p):
    r = rank(a, p)
    if a and rank(a-1, p) < r:
        return core(a-1, p)
    for i, b in enumerate(p):
        if i and p[i-1] == b:
            continue
        t = canon(p[:i] + (b-1,) + p[i+1:])
        if rank(a, t) < r:
            return core(a, t)
    return (a, p)

C = [[comb(i, j) for j in range(i+1)] for i in range(LONG+1)]

def gamma(h):
    d = len(h)-1
    assert h == h[::-1]
    work = h[:d//2+1]
    for i in range(len(work)):
        for j in range(1, min(len(work)-i-1, d-2*i)+1):
            work[i+j] -= work[i] * C[d-2*i][j]
    return tuple(work)

def poly(g):
    return sp.Poly.from_list(list(reversed(g)), z, domain=sp.ZZ)

eul = {1: [1]}
for j in range(1, LONG):
    u = eul[j]
    eul[j+1] = [(i+1)*(u[i] if i < j else 0)
                + (j+1-i)*(u[i-1] if i else 0) for i in range(j+1)]

@cache
def cuts(d):
    m = d//2
    if m <= 1:
        return ()
    f = poly(gamma(eul[d]))
    roots = f.intervals(eps=sp.Rational(1, 2**(d+12)))
    assert len(roots) == f.degree() and all(k == 1 for _, k in roots)
    result = []
    for (lo, hi), _ in roots[-(m-1):]:
        t = -(lo+hi)/2
        # Round to about 15 significant binary digits; only the signs
        # at the resulting exact rational numbers certify any new profile.
        power = max(0, 15 + int(t.q).bit_length() - int(t.p).bit_length())
        den = 1 << power
        num = -int(t*den + sp.Rational(1, 2))
        assert num < 0
        result.append(tuple(num**i * den**(m-i) for i in range(m+1)))
    return tuple(result)

def sturm(g):
    f = poly(g).sqf_part()
    chain = [f, f.diff().primitive()[1]]
    while chain[-1].degree() > 0:
        u, v = chain[-2:]
        w = u.prem(v)
        if v.LC() > 0 or (u.degree()-v.degree()+1) % 2 == 0:
            w = -w
        assert not w.is_zero
        chain.append(w.primitive()[1])
    s = [[int(sp.sign(t)) for t in values] for values in
         ([v.LC()*(-1)**v.degree() for v in chain],
          [v.TC() for v in chain], [v.LC() for v in chain])]
    def var(seq):
        seq = [i for i in seq if i]
        return sum(i != j for i,j in zip(seq,seq[1:]))
    return f.degree(), tuple(map(var,s)), s

group = Counter()
misses = Counter()
total = Counter()
lower = {}
rows = {}

def check(a, p, d, packed):
    n = a+sum(p)
    assert d == n-4
    h = []
    for _ in range(d+1):
        h.append(packed & (B-1))
        packed >>= BITS
    assert packed == 0
    g = gamma(h)
    m = d//2
    assert min(g) > 0
    good = all((-1)**(m-1-j) * sum(v*w for v,w in zip(g,weights)) > 0
               for j, weights in enumerate(cuts(d)))
    if not good:
        misses[n] += 1
        e, (vneg,vzero,vpos), signs = sturm(g)
        if vneg-vzero != e:
            print("COUNTEREXAMPLE:", (a,p), "gamma ascending", g,
                  "square-free degree", e, "Sturm signs", signs,
                  "variations", (vneg,vzero,vpos), flush=True)
            raise SystemExit
        if misses[n] == 1:
            print("First separator miss (not a failure)", n, (a,p),
                  "Sturm", e,(vneg,vzero,vpos), flush=True)
    total[n] += 1
    if n <= LONG and sum(p[1:]) <= 3:
        group["at most 3 points outside longest central line"] += 1
    if n <= TWO and len(p) == 2:
        group["exactly 2 petals"] += 1
    if n <= THREE and len(p) in (2,3):
        group["2 or 3 petals"] += 1
    if (a,p) == (9,(3,3)):
        assert g == (44,130071,11838584,163485656,463557326,215073354)
        print("Seed reproduced", flush=True)
    if (a,p) in [(54,(3,3)),(24,(33,3)),(15,(16,15)),(8,(10,9,7))]:
        print("Boundary profile", (a,p), "degree", m,
              "gamma first/last", (g[0],g[-1]), "common cuts pass", good, flush=True)

for m in range(LONG+1):
    for p in parts(m, m, 4):
        A = cap(p)
        if A < 0:
            continue
        sub = Counter()
        for v in product(*(range(b+1) for b in p)):
            if v != p:
                w = 1
                for b,j in zip(p,v):
                    w *= C[b][j]
                sub[canon(v)] += w
        previous = [(rows[t],w) for t,w in sub.items()]
        current = []
        signed_values = []
        for a in range(A+1):
            r = rank(a,p)
            d = a+m-r
            # First binomial transform in the central coordinate. S and T
            # sum (-1)^e H(Z) and (-1)^e B^(d-e) H(Z), respectively.
            S = T = 0
            for c, (e, val) in enumerate(signed_values):
                if val:
                    w = C[a][c] * val
                    S += w
                    T += w << (BITS*(d-e))
            cyclic = core(a,p) == (a,p)
            val = 0
            if cyclic:
                U, V = S, T
                for col,w in previous:
                    e, s, t = col[a]
                    U += w*s
                    V += (w*t) << (BITS*(d-e))
                # B*V-U combines the geometric sums in (B-1)Q_j.
                q, rem = divmod((V << BITS)-U, B-1)
                assert rem == 0
                val = (1 << (BITS*d)) - q   # (-1)^d H(Y)
                packed = (-1)**d * val
                assert packed > 0
                if r < 3:
                    lower[a,p] = packed
            elif r == 3 and a and len(p) >= 2 and a+m >= 6:
                packed = lower[core(a,p)]
            if r == 3 and a and len(p) >= 2 and a+m >= 6:
                check(a,p,d-1,packed)
            current.append((d, S+val, T+val))
            signed_values.append((d,val))
        rows[p] = current
    if m in (15,30,45,60):
        print("Peripheral total completed", m, "union profiles so far", sum(total.values()), flush=True)

print("Exact sweep counts (overlap between groups):", dict(group))
print("Distinct parameter profiles in union:", sum(total.values()),
      "separator misses:", dict(sorted(misses.items())))
print("Counts by n:", sorted(total.items()))
```
