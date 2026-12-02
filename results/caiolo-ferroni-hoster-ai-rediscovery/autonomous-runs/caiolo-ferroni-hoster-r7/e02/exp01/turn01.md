```python
from functools import cache
from fractions import Fraction
from math import comb
from sympy import Poly, ZZ, Symbol, oo

t = Symbol("t")

def spike_flags(r):
    # A type (a,b,c) counts e-only, (e+u)-only, and double legs.
    # The remaining legs are empty. Leg permutations preserve the matrix.
    u = (1 << r) - 1
    ranks = {}
    for a in range(r + 1):
        for b in range(r - a + 1):
            for c in range(r - a - b + 1):
                states = [1]*a + [2]*b + [3]*c + [0]*(r-a-b-c)
                basis = [0]*r
                outside = []

                def reduce(v):
                    while v and basis[v.bit_length()-1]:
                        v ^= basis[v.bit_length()-1]
                    return v

                for i, state in enumerate(states):
                    for bit, v in ((1, 1 << i), (2, u ^ (1 << i))):
                        if state & bit:
                            w = reduce(v)
                            if w:
                                basis[w.bit_length()-1] = w
                        else:
                            outside.append(v)
                if all(reduce(v) for v in outside):
                    ranks[a,b,c] = sum(bool(v) for v in basis)

    down = {}
    for U, rank in ranks.items():
        a, b, c = U
        # Coefficients of (1+X)^a (1+Y)^b (1+X+Y+Z)^c
        # count actual subsets of this representative, not just their types.
        ways = {(0,0,0): 1}
        for n, steps in ((a, [(1,0,0)]), (b, [(0,1,0)]),
                         (c, [(1,0,0),(0,1,0),(0,0,1)])):
            for _ in range(n):
                new = ways.copy()
                for (i,j,k), v in ways.items():
                    for x,y,z in steps:
                        key = (i+x,j+y,k+z)
                        new[key] = new.get(key, 0) + v
                ways = new
        down[U] = [[] for _ in range(rank)]
        for V, n in ways.items():
            if V in ranks and 0 < ranks[V] < rank:
                down[U][ranks[V]].append((V,n))

    @cache
    def flags(U, mask):
        if not mask:
            return 1
        j = mask.bit_length()
        rest = mask ^ (1 << (j-1))
        return sum(n * flags(V, rest) for V,n in down[U][j])

    top = (0,0,r)
    assert ranks[top] == r
    return [flags(top, mask) for mask in range(1 << (r-1))]

@cache
def boolean_flags(n, mask):
    if not mask:
        return 1
    q = mask.bit_length()
    return comb(n,q) * boolean_flags(q, mask ^ (1 << (q-1)))

def flag_h(f, d):
    h = f.copy()
    for i in range(d):
        bit = 1 << i
        for m in range(1 << d):
            if m & bit:
                h[m] -= h[m ^ bit]
    return h

def gamma(h, d):
    full = (1 << d) - 1
    g = [0]*(d//2 + 1)
    for s in range(1 << (d-1)):
        if not (s & (s << 1)):
            g[s.bit_count()] += h[full ^ s]
    return g

def sign_at(g, v):
    a, b = v.numerator, v.denominator
    m = len(g)-1
    n = sum(c * a**i * b**(m-i) for i,c in enumerate(g))
    return (n > 0) - (n < 0)

def common_probes(g, end):
    # From 0 toward -infinity, seek m-1 finite separators.
    m = len(g)-1
    for subdivisions in (1,4,16,64):
        probes = []
        for e in range(-24,33):
            scale = Fraction(2)**e
            for j in range(subdivisions):
                v = -scale * Fraction(subdivisions+j, subdivisions)
                want = (-1)**(len(probes)+1)
                if sign_at(g,v) == sign_at(end,v) == want:
                    probes.append(v)
                    if len(probes) == m-1:
                        return list(map(str, probes))
    return None

total = 0
for r in range(6,13):
    d = r-1
    high = 1 << (d-1)
    K = 1 << d
    f = spike_flags(r)
    g = gamma(flag_h(f,d), d)

    delta = [0]*len(f)
    for m in range(high, 2*high):
        lower = m ^ high
        q = lower.bit_length()  # zero for the empty lower flag
        delta[m] = boolean_flags(r,lower) * (r-q-1)
    hd = flag_h(delta,d)
    hb = flag_h([boolean_flags(r,m) for m in range(2*high)],d)
    assert hd[high:] == hb[high:]  # every rank set used by Theorem 4.9
    inc = gamma(hd,d)
    end = [a + K*b for a,b in zip(g,inc)]
    assert min(g) > 0 and min(end) > 0

    histogram = {}
    first_hit = None
    for k in range(K+1):
        coeffs = [a + k*b for a,b in zip(g,inc)]
        p = Poly.from_list(coeffs[::-1], gens=t, domain=ZZ)
        sf = p.sqf_part()
        nneg = int(sf.count_roots(-oo,0))  # constant term strictly positive
        key = (p.degree(), sf.degree(), nneg)
        histogram[key] = histogram.get(key,0) + 1
        if nneg < sf.degree() and first_hit is None:
            first_hit = (k,coeffs,key)
    total += K+1
    print(f"r={r} K={K} Gamma0={g} increment={inc}", flush=True)
    print("  (degree,squarefree degree,negative roots):", histogram,
          "common probes:", common_probes(g,end), "first hit:", first_hit,
          flush=True)
print("Total (r,k) tested:", total)
```
