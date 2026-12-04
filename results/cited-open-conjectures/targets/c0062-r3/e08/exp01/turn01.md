```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate, chain, product, repeat
from fractions import Fraction
from operator import add, sub
from sympy import Poly, symbols

# The creation operator is B(z)f = Exp[zX] f[X-(1-t)/z].
# Apply it to Q'_(1^b)=(t;t)_b e_b[X/(1-t)] and take [z^(n-b)]:
# Q'_(n-b,1^b)=(t;t)_b sum_{s=0}^b (-1)^(b-s) h_(n-s) e_s[X/(1-t)].
# By Hall Cauchy, pairing the sum with f gives
# (-1)^b [u^b] f[1-u/(1-t)]/(1-u), for homogeneous f of degree n.
# The division outside the plethysm is ordinary.
# In the integral principal specialization from §2.6, the leading u term
# gives J_v[-u/(1-t)]=(-u)^|v| q^Q(v), Q(v)=sum_i binom(v_i,2).

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((r,) + x for r in range(1, min(n, cap) + 1)
                 for x in parts(n-r, r))

@cache
def tr(x):
    return tuple(sum(r >= j for r in x) for j in range(1, x[0]+1)) if x else ()

@cache
def hs(x):
    return tuple(tuple(r for r in v if r) for v in product(
        *(range(x[i+1] if i+1 < len(x) else 0, r+1) for i, r in enumerate(x))))

@cache
def vs(x, r):
    return tuple(tr(v) for v in hs(tr(x)) if sum(v) == sum(x)-r)

@cache
def cells(x):
    return {(i, j): (r-j-1, tr(x)[j]-i-1)
            for i, r in enumerate(x) for j in range(r)}

@cache
def Q(x):
    return sum(r*(r-1)//2 for r in x)

# First check the whole extraction functional symbolically in t. On an
# elementary product e_rho, A_s=(-1)^s(t;t)_s[u^s]e_rho[1-u/(1-t)].
# Multiplying by e_r permits exactly w=r-1,r, with Gaussian multiplier.
# The independent reference uses only HL vertical Pieri (§6.6).
T = symbols("t")
one, zero = Poly(1, T, domain="ZZ"), Poly(0, T, domain="ZZ")

@cache
def tp(i):
    return Poly(T**i, T, domain="ZZ")

@cache
def gauss(n, r):
    if not 0 <= r <= n:
        return zero
    if r in (0, n):
        return one
    return gauss(n-1, r-1) + tp(r)*gauss(n-1, r)

@cache
def ea(rho):
    if not rho:
        return (one,)
    old, r = ea(rho[:-1]), rho[-1]
    out = [zero]*(sum(rho)+1)
    for j, p in enumerate(old):
        if p:
            for w in (r-1, r):
                out[j+w] += gauss(j+w, w)*p
    return tuple(out)

@cache
def hlvp(x, v):
    X, V = tr(x)+(0,), tr(v)
    p = one
    for j in range(len(X)-1):
        p *= gauss(X[j]-X[j+1], X[j]-(V[j] if j < len(V) else 0))
    return p

@cache
def eh(rho, x):
    if not rho:
        return one if not x else zero
    return sum((hlvp(x, v)*eh(rho[:-1], v) for v in vs(x, rho[-1])), zero)

def hook(n, b):
    return (n-b,) + (1,)*b

small = [x for n in range(1, 14) for x in sorted(parts(n, n))]
checks = 0
for rho in small:
    n, prev = sum(rho), zero
    for b in range(n):
        prev = ea(rho)[b] - (one-tp(b))*prev
        assert prev == eh(rho, hook(n, b)), (rho, b)
        checks += 1
print("Symbolic extraction vs HL Pieri on an entire basis, n=1..13:",
      checks, "polynomial equalities", flush=True)

# Regenerate actual F independently by inverting the unitriangular
# e_(lambda') -> Macdonald P matrix from vertical Pieri. Compare every
# hook against horizontal integral branching, at two exact points.
def reference(q, t):
    @cache
    def data(x):
        c, B = 1, {}
        for ij, (a, l) in cells(x).items():
            f = 1-q**a*t**(l+1)
            c *= f
            B[ij] = Fraction(f, 1-q**(a+1)*t**l)
        return c, B

    @cache
    def strip(x, v, vertical):
        _, bx = data(x)
        _, bv = data(v)
        w = Fraction(1)
        for (i, j), (_, l) in cells(v).items():
            row, col = x[i] != v[i], cells(x)[i, j][1] != l
            if vertical and col and not row:
                w *= bx[i, j]/bv[i, j]
            elif not vertical and row and not col:
                w *= bv[i, j]/bx[i, j]
        return w

    @cache
    def ep(rho, x):
        if not rho:
            return int(not x)
        return sum(strip(x, v, True)*ep(rho[:-1], v) for v in vs(x, rho[-1]))

    count = 0
    for n in range(1, 14):
        solved = {}
        for x in sorted(parts(n, n)):
            rho, cx = tr(x), data(x)[0]
            assert ep(rho, x) == 1
            row = [Fraction(int(eh(rho, hook(n, b)).eval(t))) for b in range(n)]
            for y, old in solved.items():
                w = ep(rho, y)
                if w:
                    row = [a-w*z for a, z in zip(row, old)]
            solved[x] = row
            terms = [Fraction(0)]*(n+1)
            for v in hs(x):
                terms[sum(v)] += Fraction(cx, data(v)[0])*strip(x, v, False)*q**Q(v)
            partial, poch = 0, 1
            for b in range(n):
                if b:
                    poch *= 1-t**b
                partial = terms[b]-partial
                assert poch*partial == cx*row[b], (q, t, x, b)
                count += 1
    print("Independent F comparison at (q,t) =", (q,t), ":", count,
          "exact coordinates matched", flush=True)

reference(2, 3)
reference(4, 2)

# Full grid, using dense arbitrary-precision integer polynomials in
# ascending degree. No interpolation, degree cutoff, or modular sign test.
def geom(p, e):
    if e == 1:
        return p
    s = list(accumulate(p))
    return list(map(sub, chain(s, repeat(s[-1], e-1)), chain(repeat(0, e), s)))

def ungeom(p, e):
    # [e]_t divides p iff (1-t)p/(1-t^e) has zero tail.
    d = [p[0]] + list(map(sub, p[1:], p)) + [-p[-1]]
    for i in range(e, len(d)):
        d[i] += d[i-e]
    assert len(d) > e and not any(d[-e:]), ("inexact division", e)
    return d[:-e]

def add_at(out, p, shift, op=add):
    end = shift+len(p)
    if len(out) < end:
        out.extend([0]*(end-len(out)))
    out[shift:end] = map(op, out[shift:end], p)

def weights(x, k):
    # R=(c_x/c_v) psi_(x/v). At q=t^k, R/(1-t)^(|x|-|v|)
    # is the product of [e]_t raised to the signed powers in E.
    base = Counter(k*a+l+1 for a,l in cells(x).values())
    groups = defaultdict(list)
    for v in hs(x):
        s = sum(v)
        if s == sum(x):
            continue
        E = base.copy()
        for (i,j), (a,l) in cells(v).items():
            A,L = cells(x)[i,j]
            E[k*a+l+1] -= 1
            if x[i] != v[i] and L == l:
                E[k*a+l+1] += 1
                E[k*(a+1)+l] -= 1
                E[k*A+L+1] -= 1
                E[k*(A+1)+L] += 1
        assert sum(E.values()) == sum(x)-s
        E.pop(1, None)
        groups[s].append((k*Q(v), {e:z for e,z in E.items() if z}))
    return groups

def layer(s, terms):
    # H_s=[s]_t! sum_{|v|=s} t^(kQ(v)) R/(1-t)^(n-s).
    # Factor the common rational product before combining numerators.
    keys = sorted(set().union(*(E for _, E in terms)))
    common = {e:min(E.get(e,0) for _, E in terms) for e in keys}
    start = min(z for z,_ in terms)
    num = []
    for z, E in terms:
        p = [1]
        for e in keys:
            for _ in range(E.get(e,0)-common[e]):
                p = geom(p,e)
        add_at(num,p,z-start)
    for e in range(2,s+1):
        common[e] = common.get(e,0)+1
    for e,w in sorted(common.items()):
        for _ in range(w):
            num = geom(num,e)
    for e,w in common.items():
        for _ in range(-w):
            num = ungeom(num,e)
    return [0]*start+num

total = Counter()
for m in range(3,9):
    stats = Counter()
    for a,c in product((1,2,4), repeat=2):
        x = (2*m,)*a+(m,)*c
        n = sum(x)
        for k in sorted({2,3,m,m+1}):
            groups, prev = weights(x,k), []
            assert sorted(groups) == list(range(n-2*m,n))
            for b in range(n-2*m,n):
                # Alternating partial sum AFTER the required normalization.
                p = layer(b,groups[b])
                if prev:
                    add_at(p,prev,0,sub)
                    add_at(p,prev,b)
                while p and not p[-1]:
                    p.pop()
                assert p, (x,k,b,"zero coordinate")
                lo = next(i for i,z in enumerate(p) if z)
                hi = len(p)-1
                stats["polynomials"] += 1
                stats["degrees_0_to_top"] += len(p)
                stats["positive"] += sum(z>0 for z in p)
                stats["interior_zeros"] += p[lo:].count(0)
                stats["top_degree_mismatches"] += int(hi != k*Q(x)+b*(b+1)//2)
                stats["nonunit_top"] += int(p[-1] != 1)
                if min(p) < 0:
                    d = next(i for i,z in enumerate(p) if z<0)
                    print("CANDIDATE, requires independent Pieri inversion:",
                          "lambda,mu,k,d,A =",x,hook(n,b),k,d,p[d],flush=True)
                    raise SystemExit
                if (m,a,c,k,b) in {(3,1,1,2,4),(8,4,4,9,88)}:
                    d = (lo+hi)//2
                    print("Example:", (m,a,c,k,b), "support endpoints", (lo,hi),
                          "A(lo), (d,A(d)), A(hi):", p[lo], (d,p[d]), p[-1],flush=True)
                prev = p
            # §5.2 and integral principal specialization independently give
            # C_k(lambda,1^n)=t^(kQ(lambda))*[n]_t! exactly.
            col = [1]
            for e in range(2,n+1):
                col = geom(col,e)
            assert prev == [0]*(k*Q(x))+col, (x,k,"column control")
            stats["column_controls"] += 1
    total.update(stats)
    print("m =", m, dict(stats), flush=True)
assert total["polynomials"] == 2322 and total["column_controls"] == 207
print("FULL GRID:", dict(total), "negative coefficients: 0", flush=True)
```
