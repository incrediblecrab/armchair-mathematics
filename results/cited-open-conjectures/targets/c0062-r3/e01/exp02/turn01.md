```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
from math import comb

# Polynomials are integer coefficient lists in ascending degree; [] denotes zero.
def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p

def addto(p, q, scale=1, shift=0):
    if q and scale:
        p.extend([0] * max(0, shift + len(q) - len(p)))
        for i, x in enumerate(q, shift):
            p[i] += scale * x

def times_binomial(p, r):
    q = p.copy()
    addto(q, p, -1, r)
    return q

def exact_div_binomial(p, r):
    q = p.copy()
    for i in range(r, len(q)):
        q[i] += q[i-r]
    assert len(q) > r and not any(q[-r:]), ("inexact division", r)
    return q[:-r]

# Sum products of (1-t^r)^e with signed integer exponents e.
def rational_sum(terms):
    den = Counter()
    for term in terms:
        for r, e in term.items():
            den[r] = max(den[r], -e)
    acc = []
    for term in terms:
        ex = den.copy()
        ex.update(term)
        p = [1]
        for r, e in ex.items():
            assert e >= 0
            for _ in range(e):
                p = times_binomial(p, r)
        addto(acc, p)
    trim(acc)
    for r, e in den.items():
        for _ in range(e):
            acc = exact_div_binomial(acc, r)
    return acc

def chains(shape):
    a, b, c = shape
    n = a + b + c
    for u in range(b, a+1):
        for v in range(c, b+1):
            for w in range(v, u+1):
                alpha = (w, u+v-w, n-u-v)
                if alpha[0] >= alpha[1] >= alpha[2]:
                    yield (u, v, 0), (w, 0, 0), alpha

def b_exps(shape, i, j, k):
    arm = shape[i] - j - 1
    leg = sum(s > j for s in shape[i+1:])
    return k*arm + leg + 1, k*(arm+1) + leg

@cache
def psi(big, small, k):
    # Macdonald P horizontal-strip weight: product b_small(x)/b_big(x)
    # over rows meeting the strip, excluding columns meeting it.
    newcols = {j for i in range(3) for j in range(small[i], big[i])}
    ex = Counter()
    for i in range(3):
        if big[i] == small[i]:
            continue
        for j in range(small[i]):
            if j in newcols:
                continue
            sn, sd = b_exps(small, i, j, k)
            bn, bd = b_exps(big, i, j, k)
            ex.update((sn, bd))
            ex.subtract((sd, bn))
    return ex

def normalized_monomials(shape, k):
    norm = Counter({1: -sum(shape)})
    for i, size in enumerate(shape):
        for j in range(size):
            norm[b_exps(shape, i, j, k)[0]] += 1
    groups = defaultdict(list)
    for mid, one, alpha in chains(shape):
        ex = norm.copy()
        ex.update(psi(shape, mid, k))
        ex.update(psi(mid, one, k))
        groups[alpha].append(ex)
    return {alpha: rational_sum(terms) for alpha, terms in groups.items()}

def kernel_entry(monos, mu):
    acc = []
    for weight, poly in monos.items():
        for alpha in set(permutations(weight)):
            A, B = alpha[0]-mu[0], mu[2]-alpha[2]
            for r13 in range(min(A, B)+1):
                flows = (A-r13, r13, B-r13)
                s = sum(r > 0 for r in flows)
                # Product of the three kernel weights: t^(sum(flows)-s)*(t-1)^s.
                for j in range(s+1):
                    addto(acc, poly, (-1)**(s-j)*comb(s, j), sum(flows)-s+j)
    return trim(acc)

@cache
def hl_monomials(shape):
    # Independent HL P expansion from tableaux, directly by (2.21)-(2.23).
    out = defaultdict(list)
    for mid, one, alpha in chains(shape):
        rows = [[1]*one[i] + [2]*(mid[i]-one[i]) + [3]*(shape[i]-mid[i])
                for i in range(3)]
        p = [1]
        for i, row in enumerate(rows):
            for j, (left, right) in enumerate(zip(row, row[1:])):
                below = [r[j] for r in rows[i+1:] if j < len(r)]
                if left != right and right not in below:
                    p = times_binomial(p, 1 + sum(x < right for x in below))
        addto(out[alpha], p)
    assert out[shape] == [1]
    return out

def triangular_entries(monos):
    residual = {a: p.copy() for a, p in monos.items()}
    answer = {}
    for shape in sorted(monos, reverse=True):
        p = trim(residual.pop(shape))
        answer[shape] = p
        for alpha, h in hl_monomials(shape).items():
            if alpha == shape:
                continue
            assert alpha in residual
            for d, v in enumerate(h):
                addto(residual[alpha], p, -v, d)
    assert not residual
    return answer

print("m eps k mu | first last | endpoint_coeffs | interior_zeros negatives | sum_coeffs")
count = 0
for m in (5, 6, 7):
    for eps in (0, 1):
        shape = (2*m+eps, m-eps, 0)
        for k in (2, 3):
            monos = normalized_monomials(shape, k)
            tri = triangular_entries(monos)
            for mu in ((m,m,m), (m+1,m,m-1)):
                p = kernel_entry(monos, mu)
                assert p == tri[mu], ("kernel/tableau disagreement", shape, k, mu)
                count += 1
                if not p:
                    print(m, eps, k, mu, "| zero polynomial")
                    continue
                lo = next(i for i, x in enumerate(p) if x)
                neg = [(i, x) for i, x in enumerate(p) if x < 0]
                print(m, eps, k, mu, "|", lo, len(p)-1, "|", p[lo], p[-1],
                      "|", p[lo:].count(0), len(neg), "|", sum(p))
                if neg:
                    d, x = neg[0]
                    print("COUNTEREXAMPLE:", shape[:2], mu, k, d,
                          "kernel =", x, "triangular =", tri[mu][d])
print("Full-polynomial agreements:", count)
```
