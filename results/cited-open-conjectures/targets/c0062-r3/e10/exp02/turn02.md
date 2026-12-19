```python
from collections import Counter, defaultdict
from functools import cache
from math import comb

# Independent four-variable check: extract [x^mu] Delta_t(x) J_lambda(x)/(1-t)^n
# using (4.2) and Hall duality (2.11), without row coordinates or Pieri inversion.
def extraction_weights(mu, L):
    weights = defaultdict(Counter)
    pairs = [(i, j) for j in range(len(mu)-1, 0, -1) for i in range(j)]
    def walk(x, step, offset, nonzero):
        if step == len(pairs):
            alpha = tuple(sorted((a for a in x if a), reverse=True))
            if alpha[0] <= L:
                w = weights[alpha]
                for h in range(nonzero+1):
                    w[offset+h] += (-1)**(nonzero-h)*comb(nonzero, h)
            return
        i, j = pairs[step]
        walk(x, step+1, offset, nonzero)
        # [z^r](1-z)/(1-tz) = t^(r-1)(t-1), r > 0.
        for r in range(1, x[j]+1):
            y = x.copy()
            y[i] += r
            y[j] -= r
            if y[0] <= L:
                walk(y, step+1, offset+r-1, nonzero+1)
    walk(list(mu), 0, 0, 0)
    return weights

@cache
def branching(outer, inner, k):
    # Macdonald's interlacing product in row differences. Each entry counts
    # a factor 1-t^e; negative entries put the factor in the denominator.
    f = Counter()
    a = outer + (0,)
    for i in range(2):
        for j in range(i, 2):
            h = j-i
            for sign, d in ((1, inner[i]-inner[j]), (1, a[i]-a[j+1]),
                            (-1, a[i]-inner[j]), (-1, inner[i]-a[j+1])):
                assert d >= 0
                for r in range(d):
                    f[k*(r+1)+h] += sign
                    f[k*r+h+1] -= sign
    return f

def paths(outer, alpha, k):
    if len(alpha) == 1:
        if outer == (alpha[0], 0):
            yield Counter()
        return
    p, s = outer
    for d in range(s+1):
        c = sum(alpha[:-1])-d
        if p >= c >= s and c >= alpha[0]:
            nu = (c, d)
            for f in paths(nu, alpha[:-1], k):
                f.update(branching(outer, nu, k))
                yield f

def hook_factors(lam, k):
    p, s = lam
    f = Counter({1: -p-s})
    for j in range(1, p+1):
        f[k*(p-j)+1+(j <= s)] += 1
    for j in range(1, s+1):
        f[k*(s-j)+1] += 1
    return f

@cache
def integral_monomial(lam, alpha, k):
    terms = list(paths(lam, alpha, k))
    assert terms
    H = hook_factors(lam, k)
    den = Counter()
    for f in terms:
        f.update(H)
        for e, v in f.items():
            den[e] = max(den[e], -v)
    total = []
    for f in terms:
        f.update(den)
        a = [1]
        for e, v in f.items():
            assert v >= 0
            for _ in range(v):
                b = a + [0]*e
                for i, x in enumerate(a):
                    b[i+e] -= x
                a = b
        if len(total) < len(a):
            total.extend([0]*(len(a)-len(total)))
        for i, x in enumerate(a):
            total[i] += x
    while total and not total[-1]:
        total.pop()
    for e, v in den.items():
        for _ in range(v):
            for i in range(e, len(total)):
                total[i] += total[i-e]
            assert len(total) > e and not any(total[-e:]), (alpha, k, e)
            del total[-e:]
    return total

lam = (9, 8)
checks = [
    ((8,3,3,3), 3, 24, 210, 117, 81083736992590),
    ((8,3,3,3), 7, 56, 466, 261, 366688030822632992),
    ((8,4,3,2), 3, 18, 208, 113, 87056976423869),
    ((8,4,3,2), 7, 42, 464, 253, 399925449434614289),
    ((8,4,4,1), 2, 10, 143, 76, 3157593520511),
]
for mu, k, lo, hi, d, expected in checks:
    z = Counter()
    for alpha, w in extraction_weights(mu, lam[0]).items():
        if not any(w.values()):
            continue
        a = integral_monomial(lam, alpha, k)
        for h, v in w.items():
            if v:
                for i, x in enumerate(a):
                    z[i+h] += v*x
    support = sorted(i for i, x in z.items() if x)
    assert support == list(range(lo, hi+1))
    assert min(z[i] for i in support) == z[lo] == z[hi] == 1
    assert z[d] == expected
    print(lam, mu, "k", k, "support", (lo, hi), "A(k,%d)" % d, z[d],
          "C_k(1)", sum(z.values()), flush=True)
```
