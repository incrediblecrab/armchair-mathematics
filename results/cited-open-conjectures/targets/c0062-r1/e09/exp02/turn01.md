```python
from collections import Counter
from functools import cache
from itertools import product

@cache
def hooks(shape):
    return {(i, j): (r - j - 1, sum(v > j for v in shape[i+1:]))
            for i, r in enumerate(shape) for j in range(r)}

@cache
def strips(shape, size):
    return tuple(tuple(r for r in inner if r) for inner in
                 product(*(range(v, r+1) for r, v in zip(shape, shape[1:] + (0,))))
                 if sum(shape) - sum(inner) == size)

@cache
def branch(outer, inner):
    # Exponent of each (1-q^a t^b) in (c_outer/c_inner)*psi_{outer/inner}.
    O, I = hooks(outer), hooks(inner)
    removed = O.keys() - I.keys()
    rows, cols = {i for i, j in removed}, {j for i, j in removed}
    factors = Counter()
    for diagram, sign in ((O, 1), (I, -1)):
        for (i, j), (a, l) in diagram.items():
            h = (a+1, l) if i in rows and j not in cols else (a, l+1)
            factors[h] += sign
    return {h: v for h, v in factors.items() if v}

weights = {(4,3): (1,0), (4,4): (-1,0), (5,4): (1,1),
           (5,2): (-1,1), (5,3): (0,-1), (5,5): (0,-1)}

def terms(s, k, swap):
    lam = (5,)*s + (3,)*s + (1,)*s
    for (a,b), weight in weights.items():
        if swap:
            a,b = b,a
        for eta in strips(lam, a):
            for nu in strips(eta, b):
                f = Counter()
                for edge in (branch(lam, eta), branch(eta, nu)):
                    for (i,j), v in edge.items():
                        f[k*i+j] += v
                shift = k * sum(r*(r-1)//2 for r in nu)
                yield shift, weight, f

def mul_binomial(p, h):
    g = p + [0]*h
    for i, x in enumerate(p):
        g[i+h] -= x
    return g

def div_binomial(p, h):
    assert len(p) > h
    g = p.copy()
    for i in range(h, len(g)):
        g[i] += g[i-h]
    assert not any(g[-h:]), ("inexact division", h)
    return g[:-h]

def normalized(s, k, swap=False):
    ts = list(terms(s, k, swap))
    hs = sorted(set().union(*(f.keys() for _, _, f in ts)))
    common = Counter({h: min(f[h] for _, _, f in ts) for h in hs})
    result = []
    for shift, (c0,c1), f in ts:
        p = [1]
        for h in hs:
            for _ in range(f[h] - common[h]):
                p = mul_binomial(p, h)
        need = shift + len(p) + 1
        if need > len(result):
            result.extend([0]*(need-len(result)))
        for i, x in enumerate(p, shift):
            result[i] += c0*x
            result[i+1] += c1*x
    while result and result[-1] == 0:
        result.pop()
    assert result
    m = 9*s-7
    common.update(range(1, m+1))
    common[1] -= 9*s  # (t;t)_m/(1-t)^(9s), including the full tail factorial
    for h, v in sorted(common.items()):
        for _ in range(max(0,v)):
            result = mul_binomial(result, h)
    for h, v in sorted(common.items()):
        for _ in range(max(0,-v)):
            result = div_binomial(result, h)
    return result

for s,k in ((2,3), (2,11), (2,56), (3,3), (3,11)):
    p = normalized(s,k)
    assert p == normalized(s,k,True), ("strip order mismatch",s,k)
    lo, hi = next(i for i,v in enumerate(p) if v), len(p)-1
    d = (lo+hi)//2
    neg = [(i,v) for i,v in enumerate(p) if v < 0]
    print(dict(s=s,k=k,support_bounds=(lo,hi),interior_zeros=p[lo:].count(0),
               negative_count=len(neg),first_negatives=neg[:3],
               endpoints=(p[lo],p[hi]),midpoint=(d,p[d])), flush=True)
```
