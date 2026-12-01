```python
from functools import cache, lru_cache, reduce
from itertools import product
from math import comb, gcd

@cache
def gb(q, n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gb(q, n-1, k-1) + q**k * gb(q, n-1, k)

@cache
def spanning(s, j, k):
    # k-point subsets spanning one specified rank-j projective flat.
    if k < j:
        return 0
    n = (s**j - 1) // (s - 1)
    if k > n:
        return 0
    return comb(n, k) - sum(gb(s, j, h)*spanning(s, h, k) for h in range(j))

@cache
def eligible(s, j, k, deficiency):
    lo = max(0, k - deficiency + 1)
    return sum(gb(s, j, h)*spanning(s, h, k)
               for h in range(lo, min(j, k)+1))

@lru_cache(maxsize=32000)
def times_bracket(f, h):
    # Gamma-basis multiplication by 1+x+...+x^h.
    out = [0]*(len(f) + h//2)
    for i in range(h//2+1):
        c = (-1)**i * comb(h-i, i)
        for j, v in enumerate(f):
            out[i+j] += c*v
    return tuple(out)

def from_lower(r, children, want_H):
    # Propositions 4.6 and 4.7. For rank gap h the signed multipliers
    # on F(lower) are [h+1]_x for F and [h]_x for H.
    F = [0]*(1+r//2)
    H = [0]*(1+(r-1)//2) if want_H else None
    for multiplicity, rank, f in children:
        h = r-rank
        c = multiplicity if h % 2 else -multiplicity
        for k, v in enumerate(times_bracket(f, h)):
            F[k] += c*v
        if want_H:
            for k, v in enumerate(times_bracket(f, h-1)):
                H[k] += c*v
    return tuple(F), tuple(H) if want_H else None

@cache
def prod_F(q, i, k):
    # Lower interval of a proper-first flat: L_q(i) times Boolean(k).
    if i+k == 0:
        return (1,)
    return from_lower(i+k, (
        (gb(q, i, u)*comb(k, v), u+v, prod_F(q, u, v))
        for u in range(i+1) for v in range(k+1) if u+v < i+k
    ), False)[0]

def free_products(a, bmax, q, s):
    F, G = [], []
    for j in range(bmax+1):
        lower = [(gb(s, j, h), a+h, F[h]) for h in range(j)]
        for i in range(a):
            first = gb(q, a, i)
            for k in range(a+j-i):
                n = eligible(s, j, k, a-i)
                if n:
                    lower.append((first*n, i+k, prod_F(q, i, k)))
        f, g = from_lower(a+j, lower, True)
        F.append(f)
        G.append(g)
    return G

def primitive(f):
    while f and not f[-1]:
        f.pop()
    if not f:
        return []
    c = reduce(gcd, f, 0)
    return [v//c for v in f]

def sturm(g):
    a = primitive(list(g))
    b = primitive([i*a[i] for i in range(1, len(a))])
    chain = [a]
    while b:
        chain.append(b)
        rem = a[:]
        while len(rem) >= len(b):
            shift = len(rem)-len(b)
            c = rem[-1] if b[-1] > 0 else -rem[-1]
            rem = [v*abs(b[-1]) for v in rem]
            for i, v in enumerate(b):
                rem[shift+i] -= c*v
            rem = primitive(rem)
        a, b = b, [-v for v in rem]
    def variations(vals):
        signs = [v > 0 for v in vals if v]
        return sum(i != j for i, j in zip(signs, signs[1:]))
    return (len(chain[-1])-1,
            variations([f[-1]*(-1)**(len(f)-1) for f in chain]),
            variations([f[0] for f in chain]),
            variations([f[-1] for f in chain]))

assert free_products(1, 2, 2, 2)[2] == (3, 5)  # U_{3,4}, Example 4.4
assert free_products(2, 1, 2, 2)[1] == (2, 3)

small = (2, 3, 4, 5, 7, 8, 9, 16)
pairs = set(product(small, repeat=2))
for m in (3, 7):
    for u, v in ((1,1), (1,2), (2,1), (1,4), (4,1), (2,3), (3,2)):
        pairs.add((2**(m*u), 2**(m*v)))

counts, kurtz, worst = {}, {}, {}
for q, s in sorted(pairs):
    for a in range(3, 12):
        gs = free_products(a, 14-a, q, s)
        for b in range(max(3, 9-a), 15-a):
            r, g = a+b, gs[b]
            d = (r-1)//2
            key = (a, b, q, s)
            cert = sturm(g)
            if cert != (0, d, 0, 0):
                import sympy as sp
                t = sp.Symbol("t")
                p = sp.Poly.from_list(list(reversed(g)), t)
                sq = p.sqf_part()
                neg = sq.count_roots(-sp.oo, 0)
                print("EXCEPTION", key, "gamma", g, "Sturm", cert,
                      "square-free degree, negative count", sq.degree(), neg,
                      flush=True)
                if neg < sq.degree():
                    raise SystemExit
            counts[r] = counts.get(r, 0)+1
            strong = True
            for i in range(1, d):
                num, den = g[i]**2, g[i-1]*g[i+1]
                assert den > 0
                strong &= num > 4*den
                if r not in worst or num*worst[r][1] < worst[r][0]*den:
                    worst[r] = num, den, key, i
            kurtz[r] = kurtz.get(r, 0)+int(strong)
            if key == (4, 5, 2, 3):
                print("anchor (a,b,q,s)", key, "gamma ascending", g,
                      "gcd degree and Sturm variations", cert, flush=True)

print("field pairs", len(pairs), "total", sum(counts.values()))
for r in sorted(counts):
    num, den, key, i = worst[r]
    print("rank", r, "tested", counts[r], "strict Kurtz", kurtz[r],
          "min floor(10000*g_i^2/(g_{i-1}g_{i+1}))", 10000*num//den,
          "at (a,b,q,s),i", key, i)
```
