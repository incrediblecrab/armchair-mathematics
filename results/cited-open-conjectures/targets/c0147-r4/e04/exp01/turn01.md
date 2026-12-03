```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import factorial, prod

p = 2**127 - 1

def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for rest in partitions(n-a, a):
            yield (a,) + rest

@cache
def character(beta, rho):
    if not rho:
        return 1
    r = rho[0]
    value = 0
    for i, b in enumerate(beta):
        c = b-r
        if c < 0 or c in beta:
            continue
        height = sum(c < u < b for u in beta)
        new = tuple(sorted(beta[:i] + (c,) + beta[i+1:], reverse=True))
        value += (-1)**height * character(new, rho[1:])
    return value

def schur_data(mu):
    n = sum(mu)
    types = list(partitions(n, n))
    shapes = sorted(lam for lam in types if all(
        sum(lam[:i]) <= sum(mu[:i]) for i in range(1, len(mu)+1)))
    assert shapes[-1] == mu
    z = [prod(r**a * factorial(a) for r, a in Counter(rho).items())
         for rho in types]
    X = []
    for lam in shapes:
        beta = tuple(a + len(lam)-1-i for i, a in enumerate(lam))
        X.append([character(beta, rho) for rho in types])
    pairs = []
    for i, row in enumerate(X[:-1]):
        for j in range(i, len(X)):
            terms = [(r, a*b) for r, (a, b) in enumerate(zip(row, X[j]))
                     if a and b]
            assert sum(v * (factorial(n)//z[r]) for r, v in terms) == (
                factorial(n) if i == j else 0)
            pairs.append((i, j, terms))
    return shapes, types, [pow(v, -1, p) for v in z], pairs

def solve_monic(G):
    h = len(G)
    A = [row[:-1] + [(-row[-1]) % p] for row in G]
    for i in range(h):
        j = next((j for j in range(i, h) if A[j][i]), None)
        if j is None:
            return None
        A[i], A[j] = A[j], A[i]
        inv = pow(A[i][i], -1, p)
        tail = [a*inv % p for a in A[i][i+1:]]
        A[i][i+1:] = tail
        for row in A[i+1:]:
            f = row[i]
            if f:
                row[i+1:] = [(a-f*b) % p for a, b in zip(row[i+1:], tail)]
    c = [0]*h + [1]
    for i in reversed(range(h)):
        c[i] = (A[i][-1] - sum(A[i][j]*c[j] for j in range(i+1, h))) % p
    assert all(sum(a*b for a, b in zip(row, c)) % p == 0 for row in G)
    return c

def evaluate(q, k, exps, data):
    shapes, types, iz, pairs = data
    n = sum(shapes[-1])
    powers = [pow(q, r, p) for r in range(max(k*n, max(exps))+1)]
    if any(powers[k*r] == 1 for r in range(1, n+1)):
        return None
    cell = prod(1-powers[e] for e in exps) % p
    if not cell:
        return None
    ratio = [0] + [(1-powers[r])*pow(1-powers[k*r], -1, p) % p
                   for r in range(1, n+1)]
    w = [v*prod(ratio[r] for r in rho) % p for v, rho in zip(iz, types)]
    h = len(shapes)-1
    G = [[0]*(h+1) for _ in range(h)]
    for i, j, terms in pairs:
        g = sum(v*w[r] for r, v in terms) % p
        G[i][j] = g
        if j < h:
            G[j][i] = g
    c = solve_monic(G)
    return None if c is None else [cell*a % p for a in c]

def interpolation_rows(nodes):
    F = [1]
    for x in nodes:
        F = [(a-x*b) % p for a, b in zip([0]+F, F+[0])]
    N = len(nodes)
    rows = []
    for x in nodes:
        Q = [0]*(N-1) + [1]
        for j in reversed(range(N-1)):
            Q[j] = (F[j+1]+x*Q[j+1]) % p
        assert (F[0]+x*Q[0]) % p == 0
        den = prod(x-y for y in nodes if y != x) % p
        inv = pow(den, -1, p)
        rows.append([a*inv % p for a in Q])
    return list(zip(*rows))

def batch(mu, k, data):
    shapes = data[0]
    n = sum(mu)
    bound = factorial(n)*(2*n)**n
    assert 2*bound < p
    exps = [width-j + k*(1+sum(w >= j for w in mu[i+1:]))
            for i, width in enumerate(mu) for j in range(1, width+1)]
    L = sum(exps)
    nodes, values = [], []
    q = 2
    while len(nodes) <= L:
        val = evaluate(q, k, exps, data)
        if val is not None:
            nodes.append(q)
            values.append(val)
        q += 1
    W = interpolation_rows(nodes)
    diagonal = [1]
    for e in exps:
        diagonal = [a-b for a, b in zip(diagonal+[0]*e, [0]*e+diagonal)]

    zeros, pos, neg, holes, asymmetric = [], 0, 0, 0, 0
    max_abs_B, max_C, first_negative = 0, 0, None
    for lam, vals in zip(shapes, zip(*values)):
        residues = [sum(a*b for a, b in zip(row, vals)) % p for row in W]
        B = [v if v <= p//2 else v-p for v in residues]
        max_abs_B = max(max_abs_B, max(map(abs, B)))
        assert max_abs_B <= bound
        if lam == mu:
            assert B == diagonal
        C = B
        for _ in range(n):
            partial = list(accumulate(C))
            assert partial[-1] == 0, ("nonzero integer remainder", mu, k, lam)
            C = partial[:-1]
        assert len(C) == L-n+1
        support = [d for d, v in enumerate(C) if v]
        if not support:
            zeros.append(lam)
            continue
        holes += support[-1]-support[0]+1-len(support)
        asymmetric += (C != C[::-1])
        pos += sum(v > 0 for v in C)
        neg += sum(v < 0 for v in C)
        max_C = max(max_C, max(C))
        if first_negative is None and min(C) < 0:
            d = next(i for i, v in enumerate(C) if v < 0)
            first_negative = (mu, lam, k, d, C[d], B[:d+1])
    print(dict(mu=mu, k=k, L=L, points=len(nodes), skipped=q-2-len(nodes),
               nonzero=len(shapes)-len(zeros), zero=len(zeros),
               positive_entries=pos, negative_entries=neg, interior_zeros=holes,
               nonpalindromic=asymmetric, max_abs_B=max_abs_B, max_C=max_C),
          flush=True)
    if first_negative is not None:
        print("CERTIFICATE (mu,lambda,k,d,value,B[0:d+1]):", first_negative,
              flush=True)

for mu in [(5,4,2,1), (5,4,3,1)]:
    data = schur_data(mu)
    for k in (3, 4, 5):
        batch(mu, k, data)
    character.cache_clear()
```
