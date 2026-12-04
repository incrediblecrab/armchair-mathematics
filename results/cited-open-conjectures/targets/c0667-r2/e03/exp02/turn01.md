```python
from fractions import Fraction
from functools import cache

D = 1 << 72
S = 1 << 96

def last_true(lo, hi, pred):
    assert pred(lo) and not pred(hi)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if pred(mid):
            lo = mid
        else:
            hi = mid
    return lo

def sturm(a, q, weights):
    # Sign variations of leading minors at a/q; weights are squared edge weights.
    q2 = q*q
    prev, cur = 1, a
    sign, changes = 1, 0
    if cur < 0:
        sign, changes = -1, 1
    for w in weights:
        prev, cur = cur, a*cur - w*q2*prev
        if cur:
            s = 1 if cur > 0 else -1
            changes += s != sign
            sign = s
    return changes

def path_pair(a, q2, j):
    # q^j p_j(a/q), q^(j-1) p_(j-1)(a/q), with p_-1=0.
    prev, cur = 0, 1
    for _ in range(j):
        prev, cur = cur, a*cur - q2*prev
    return cur, prev

@cache
def path_cut(m, rank):
    w = (1,)*(m-1)
    return last_true(0, 2*S, lambda a: sturm(a, S, w) >= rank)

def comb_roots(m, d, k):
    w = (1,)*(m-1)
    q2, qd = D*D, D**d
    def above(a, rank, cut):
        p, prev = path_pair(a, q2, d-1)
        num = (a*a-k*q2)*p - 2*a*q2*prev
        den = a*qd
        v = num*S
        if v <= cut*den:
            return True
        if v >= (cut+1)*den:
            return False
        return sturm(num, den, w) >= rank
    return tuple(last_true(2*D, 16*D,
                           lambda a: above(a, rank, path_cut(m, rank)))
                 for rank in (1, 2))

def gap(roots):
    x, y = roots
    return x-y-1, x-y+1  # strict bounds in units of 1/D

@cache
def comets(n):
    rows = []
    for k in range((n-2)//2+1):
        ell = n-2*k
        w = (k,) + (1,)*(ell-1) + (k,) if k else (1,)*(n-1)
        roots = tuple(last_true(0, 16*D, lambda a: sturm(a, D, w) >= rank)
                      for rank in (1, 2))
        rows.append((k, roots, gap(roots)))
    return rows

@cache
def comet_min(n):
    gs = [r[2] for r in comets(n)]
    lo, hi = min(x for x, y in gs), min(y for x, y in gs)
    assert lo > 0
    return lo, hi

@cache
def one_comet_upper(n):
    # Certify both top roots of C(5,n-10) inside 5/2 +/- 1/q.
    ell = n-10
    def count(a, q):
        p, prev = path_pair(a, q*q, ell-2)
        h = (a*a-5*q*q)*p - a*q*q*prev
        den = a*q**(ell-1)
        return int(h < den) + int(h < -den)
    for b in range(n-12, 1, -1):
        q = 1 << b
        a = 5*q//2
        if count(a-1, q) == 2 and count(a+1, q) == 0:
            return Fraction(2, q)
    raise ArithmeticError(("comet bracket", n))

trees = {}
for m in range(5, 50):
    for d in range(1, (200-3*m)//(m+1)+1):
        for k in range(3, (200-(m+1)*d)//m+1):
            n = (m+1)*d-1+m*k
            if n >= 22:
                roots = comb_roots(m,d,k)
                assert gap(roots)[0] > 0
                trees[n,m,d,k] = roots

def exact_ratio(t):
    lo, hi = gap(trees[t])
    clo, chi = comet_min(t[0])
    return Fraction(lo, chi), Fraction(hi, clo)

small = [t for t in trees if t[0] <= 32]
cap = min(exact_ratio(t)[1] for t in small)
bounds = {}
for t, roots in trees.items():
    n = t[0]
    lower = Fraction(gap(roots)[0], D) / one_comet_upper(n)
    bounds[t] = exact_ratio(t) if n <= 32 or lower <= cap else (lower, None)

winner = min((t for t in trees if bounds[t][1] is not None),
             key=lambda t: bounds[t][1])
rlo, rhi = bounds[winner]
other = min((b[0], t) for t,b in bounds.items() if t != winner)
assert rhi < other[0]
n,m,d,k = winner
cs = comets(n)
ck, croots, cg = min(cs, key=lambda r:r[2][1])
other_c = min(r[2][0] for r in cs if r[0] != ck)
assert cg[1] < other_c

def decimal_bounds(lo, hi, places=9):
    scale = 10**places
    return (lo.numerator*scale//lo.denominator,
            -((-hi.numerator*scale)//hi.denominator), scale)

print("triples, represented orders, min/max order:",
      len(trees), len({t[0] for t in trees}), min(t[0] for t in trees), max(t[0] for t in trees))
print("winner (n,m,d,k), D:", winner, D)
print("comb lower root numerators, scaled gap:", trees[winner], gap(trees[winner]))
print("winning comet (k,ell), lower root numerators, scaled gap:", (ck,n-2*ck), croots, cg)
print("smallest other comet lower gap numerator:", other_c)
print("family-minimum ratio endpoints:", rlo, rhi)
print("outward decimal ratio numerators and denominator:", decimal_bounds(rlo,rhi))
print("certified lower bound for all other ratios:", other)
for a,b in [(22,39),(40,79),(80,119),(120,159),(160,199)]:
    group = [v[0] for t,v in bounds.items() if a <= t[0] <= b]
    print("order band, triples, floor of certified ratio lower bound:", a,b,len(group),int(min(group)))
```
