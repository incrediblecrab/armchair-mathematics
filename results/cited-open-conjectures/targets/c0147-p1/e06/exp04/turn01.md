```python
from collections import Counter
from functools import cache
from itertools import accumulate, permutations
from math import prod
from sympy import ZZ
from sympy.polys.rings import ring

R, q, t = ring("q,t", ZZ)
mu = (8, 7)
delta = (2, 1, 0)
target = (7, 6, 5)  # (5,5,5) + delta

def height(shape, j):
    return sum(r >= j for r in shape)

# A Counter represents a product of (1-q^a t^b) to signed powers.
def strip(old, new):
    w = Counter()
    for i, r in enumerate(old):
        if r == new[i]:
            continue
        for j in range(1, r + 1):
            if height(old, j) != height(new, j):
                continue
            l = height(old, j) - i - 1
            a, A = r - j, new[i] - j
            w[a, l + 1] += 1
            w[A + 1, l] += 1
            w[a + 1, l] -= 1
            w[A, l + 1] -= 1
    return w

cell = Counter((r-j, height(mu, j)-i)
               for i, r in enumerate(mu) for j in range(1, r+1))

groups = []
for p in permutations(range(3)):
    sign = (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3))
    a, b, c = (target[i] - delta[p[i]] for i in range(3))
    terms = []
    for u in range(7, 9):
        v = a + b - u
        if not (0 <= v <= 7 and v <= a <= u):
            continue
        mid = (u, v) if v else (u,)
        w = cell.copy()
        w.update(strip((a,), mid))
        w.update(strip(mid, mu))
        terms.append(w)
    groups.append((sign, (a, b, c), terms))

@cache
def binomial(e):
    a, b = e
    return R.one - q**a * t**b

chains = [(s, w) for s, _, terms in groups for w in terms]
keys = sorted(set().union(*(w.keys() for _, w in chains)))
lower = {e: min(w[e] for _, w in chains) for e in keys}
F = R.zero
for sign, w in chains:
    F += sign * prod((binomial(e)**(w[e]-lower[e]) for e in keys
                      if w[e] != lower[e]), start=R.one)
for e in keys:
    if lower[e] > 0:
        F *= binomial(e)**lower[e]
for e in keys:
    if lower[e] < 0:
        F = F.exquo(binomial(e)**(-lower[e]))
G = F.exquo((q-t)*(q**2-t))
assert F == (q-t)*(q**2-t)*G

def trim(v):
    while v and v[-1] == 0:
        v.pop()
    return v

def specialize(f, k):
    v = [0]*(1 + max(a+k*b for a, b in f))
    for (a, b), z in f.items():
        v[a+k*b] += int(z)
    return trim(v)

assert not specialize(F, 1) and not specialize(F, 2)
for name, f in [('F', F), ('G', G)]:
    z = min(f.values())
    print(name, 'bidegree', (max(a for a,b in f), max(b for a,b in f)),
          'terms', len(f), 'minimum', int(z), 'at',
          sorted(e for e in f if f[e] == z)[:3])
print('alternant (sign, content, number of chains):',
      [(s, w, len(terms)) for s, w, terms in groups])

def times_qinteger(v, e):
    partial = [0, *accumulate(v)]
    return [partial[min(i+1, len(v))] - partial[max(0, i+1-e)]
            for i in range(len(v)+e-1)]

def divide_by_one_minus_q(v, power):
    for _ in range(power):
        v = list(accumulate(v))
        assert v.pop() == 0
    return v

def chain_coefficient(w, k, d):
    exps = Counter({1: -15})
    for (a, b), m in w.items():
        exps[a+k*b] += m
    v = [1] + [0]*d
    for e, m in exps.items():
        for _ in range(abs(m)):
            if m > 0:
                for i in range(d, e-1, -1):
                    v[i] -= v[i-e]
            else:
                for i in range(e, d+1):
                    v[i] += v[i-e]
    return v[d]

counts, profiles = Counter(), Counter()
negative, gaps, decreases = [], [], []
for k in range(3, 50):
    h = 17 + 11*k
    v = times_qinteger(times_qinteger(specialize(G, k), k-1), k-2)
    N = divide_by_one_minus_q([0, 0, 0] + v, 13)
    assert N == divide_by_one_minus_q(specialize(F, k), 15)
    assert len(N) <= 2*h+1
    N += [0]*(2*h+1-len(N))
    assert N == N[::-1]
    nz = [d for d, z in enumerate(N) if z]
    if not nz:
        profiles['identically zero'] += 1
        counts['zero'] += len(N)
        continue
    lo, hi = nz[0], nz[-1]
    profiles[(lo, 2*h-hi, N[lo])] += 1
    counts.update({'positive': sum(z > 0 for z in N),
                   'zero': N.count(0), 'negative': sum(z < 0 for z in N),
                   'midpoint-inclusive entries': h+1})
    if len(nz) != hi-lo+1:
        gaps.append(k)
    if any(N[d] < N[d-1] for d in range(1, h+1)):
        decreases.append(k)
    negative.extend((k, d, N[d]) for d in range(h+1) if N[d] < 0)
    if k in (3, 4, 5, 10, 25, 49):
        signed = [s*sum(chain_coefficient(w, k, lo) for w in terms)
                  for s, _, terms in groups]
        assert sum(signed) == N[lo]
        print('k', k, 'support endpoints', (lo, hi), 'first six', N[lo:lo+6],
              'signed leading terms', signed, 'midpoint', (h, N[h]))

print('counts', dict(counts))
print('(first degree, codistance of last degree, first coefficient):', dict(profiles))
print('gaps', gaps, 'decreases before midpoint', decreases, 'negative hits', negative[:10])
```
