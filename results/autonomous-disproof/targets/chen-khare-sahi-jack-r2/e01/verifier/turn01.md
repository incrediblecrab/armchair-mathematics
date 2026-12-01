```python
from collections import Counter, defaultdict
from itertools import product
from math import factorial, prod
import sympy as sp

n = 5
def partitions(d, cap):
    if d == 0:
        yield ()
    for k in range(min(d, cap), 0, -1):
        for rest in partitions(d-k, k):
            yield (k,) + rest

parts = [list(partitions(d, n)) for d in range(6)]
index = [{a: i for i, a in enumerate(ps)} for ps in parts]

def dominates(a, b):
    return sum(a) == sum(b) and all(sum(a[:k]) >= sum(b[:k]) for k in range(1, n+1))

def z(a):
    return prod(k**v * factorial(v) for k, v in Counter(a).items())

def monomial_from_power(d):
    # Column eta: expand prod_j sum_i x_i**eta_j. Count just the
    # descending representative of each orbit to get its m coefficient.
    ps = parts[d]
    B = sp.zeros(len(ps))
    for j, eta in enumerate(ps):
        for assignment in product(range(n), repeat=len(eta)):
            exp = [0]*n
            for i, k in zip(assignment, eta):
                exp[i] += k
            if exp == sorted(exp, reverse=True):
                B[index[d][tuple(k for k in exp if k)], j] += 1
    return B

def normalized_jacks(d, tau):
    ps = parts[d]
    B = monomial_from_power(d)
    M = B.inv()
    H = sp.diag(*(z(a)*sp.Rational(tau)**(-len(a)) for a in ps))
    Q = {}
    for i in reversed(range(len(ps))):
        v = M[:, i]
        for u in Q.values():
            v = v - u * (u.dot(H*v) / u.dot(H*u))
        mv = B*v
        assert mv[i] == 1 and all(not mv[j] or dominates(ps[i], b) for j,b in enumerate(ps))
        Q[ps[i]] = v
    J = sp.Matrix.hstack(*(Q[a] for a in ps))
    assert (J.T*H*J).is_diagonal()
    ones = sp.Matrix([n**len(a) for a in ps])
    norms = [ones.dot(J[:,i]) for i in range(len(ps))]
    return J*sp.diag(*(1/u for u in norms)), norms

S = {}
for d in range(1, 6):
    S[d], dims = normalized_jacks(d, 1)
print("order, Schur evaluations:", parts[5], dims)
T, norms = normalized_jacks(5, sp.Rational(3,2))
a, b = (3,2), (3,1,1)
assert dominates(a,b)
i, j = index[5][a], index[5][b]
target = T[:,i] - T[:,j]
weights = sp.Matrix([[358,345,336,336,336,336,0]])
L = weights * S[5].inv()
print("Jack evaluations:", norms[i], norms[j])
print("normalized Schur coordinates:", list(S[5].inv()*target))
print("L on power sums:", list(L))
print("L(target):", (L*target)[0])

def multiply(d, v, e, w):
    out = sp.zeros(len(parts[d+e]), 1)
    for a, x in zip(parts[d], v):
        for b, y in zip(parts[e], w):
            out[index[d+e][tuple(sorted(a+b, reverse=True))]] += x*y
    return out

# Include every strict comparable pair, not only covers, and pure factors.
factors = []
for d in range(1, 6):
    for i, a in enumerate(parts[d]):
        factors.append((d, S[d][:,i], False, True))
        for j, b in enumerate(parts[d]):
            if a != b and dominates(a,b):
                cover = not any(c != a and c != b and dominates(a,c) and dominates(c,b)
                                for c in parts[d])
                factors.append((d, S[d][:,i]-S[d][:,j], True, cover))

all_scores = defaultdict(list)
cover_scores = defaultdict(list)
def enumerate_products(d, v, start, degrees, has_difference, covers_only):
    if d == 5:
        score = 25*(L*v)[0]
        all_scores[degrees].append(score)
        if has_difference and covers_only:
            cover_scores[degrees].append(score)
        return
    for k in range(start, len(factors)):
        e, w, diff, cover = factors[k]
        if d+e > 5:
            break
        enumerate_products(d+e, multiply(d,v,e,w), k, degrees+(e,),
                           has_difference or diff, covers_only and cover)

enumerate_products(0, sp.Matrix([1]), 0, (), False, True)
for degrees, scores in sorted(all_scores.items()):
    print(degrees, "all: count, min(25L) =", len(scores), min(scores),
          "; cover products with a difference:", sorted(cover_scores[degrees]))
print("total products:", sum(map(len, all_scores.values())))
```
