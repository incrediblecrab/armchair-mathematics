```python
from collections import defaultdict
from functools import cache
from itertools import product
import sympy as S

q = S.symbols("q")
def poly(x):
    return S.Poly(x, q, domain=S.ZZ)

# Evaluate raw constant terms at B, then recover their signed coefficients.
# Each coefficient has absolute value <= 3 * 2^18 * 9^34:
# three inverse e1 terms, eighteen weight factors, at most 9^34 tableaux.
bits = 144
B = 1 << bits
assert 3 * 2**18 * 9**34 < B // 2

def unpack(x, degree_bound):
    coeff = []
    while x:
        a = ((x + B//2) % B) - B//2
        coeff.append(a)
        x = (x-a) >> bits
    assert len(coeff) <= degree_bound + 1
    return S.Poly.from_list(coeff[::-1] or [0], q, domain=S.ZZ)

weight = {(0, 0, 0): 1}
for i, j in product(range(3), repeat=2):
    if i == j:
        continue
    for v in range(3):
        w = defaultdict(int, weight)
        for e, a in weight.items():
            f = list(e)
            f[i] += 1
            f[j] -= 1
            w[tuple(f)] -= a << (bits*v)
        weight = dict(w)

@cache
def strips(sh):
    # All partitions left after removing a horizontal strip.
    bounds = [range(b, a+1) for a, b in zip(sh, sh[1:] + (0,))]
    return tuple((tuple(x for x in t if x), sum(sh)-sum(t))
                 for t in product(*bounds))

@cache
def schur_weight(sh, prev, j):
    # Sizes of the preceding full three-letter groups are fixed by prev.
    # The current group has j letters with weights 1, B, ..., B^(j-1).
    if len(sh) > 3*len(prev) + j:
        return 0
    rem = sum(sh) - sum(prev)
    if rem < 0:
        return 0
    if not prev and j == 1:
        return 1
    if j == 1:
        return sum(schur_weight(t, prev[:-1], 3)
                   for t, d in strips(sh) if d == rem)
    return sum(schur_weight(t, prev, j-1) << (bits*(j-1)*d)
               for t, d in strips(sh) if d <= rem)

@cache
def projection(h, extra, sh):
    assert sum(sh) == 3*h + extra
    weights = defaultdict(int)
    for e, a in weight.items():
        for j in (range(3) if extra else (-1,)):
            g = tuple(sorted(h + int(i == j) - e[i] for i in range(3)))
            if g[0] >= 0:
                weights[g] += a
    val = sum(a * schur_weight(sh, g[:2], 3) for g, a in weights.items() if a)
    return unpack(val, 2*sum(sh) + 18)

def predecessors(sh):
    return [tuple(x for x in sh[:i] + (a-1,) + sh[i+1:] if x)
            for i, a in enumerate(sh) if i+1 == len(sh) or a > sh[i+1]]

def Lfactor(sh):
    p = poly(1)
    for i, a in enumerate(sh):
        for j in range(1, a+1):
            v = a-j + 3*(1 + sum(b >= j for b in sh[i+1:]))
            p *= S.Poly.from_list([1]*v, q, domain=S.ZZ)
    return p

for m in range(3):
    h = 5+3*m
    rho, alpha, beta = (h,h,h), (h+1,h,h), (h,h,h,1)
    z = (m+2,)*7 + (m+1,m)
    nr, na = projection(h,0,rho), projection(h,1,alpha)
    assert not nr.is_zero and not na.is_zero

    def scaled_R(sh):
        u = sum((projection(h,0,t) for t in predecessors(sh)), poly(0))
        return u*na - projection(h,1,sh)*nr

    den = scaled_R(beta)
    L = Lfactor(beta)
    H = L.degree()
    assert not den.is_zero
    for i in (0,7,8):
        if m == 0 and i == 7:
            continue
        t = list(z)
        t[i] += 1
        lam = tuple(x for x in t if x)
        num = scaled_R(lam)
        C = (L*num).exquo(den)
        c = [int(C.nth(d)) for d in range(H+1)]
        assert C.degree() <= H and c == c[::-1]
        support = [d for d,a in enumerate(c) if a]
        negative = [(d,c[d]) for d in support if c[d] < 0]
        print("m,row,lambda,H:", m,i+1,lam,H,
              "nonzero:",len(support),"negative:",len(negative),
              "first_negative:",negative[:1],
              "support_ends:",(support[0],support[-1]) if support else None,
              "first_three:",c[support[0]:support[0]+3] if support else [],
              "middle:",c[H//2], flush=True)
        if support:
            # Compact exact certificate C/L, independent of printing all of C.
            g = num.gcd(den)
            a,b = num.exquo(g),den.exquo(g)
            print("C/L =", S.factor(a.as_expr()), "/", S.factor(b.as_expr()),
                  flush=True)
    schur_weight.cache_clear()
    strips.cache_clear()
```
