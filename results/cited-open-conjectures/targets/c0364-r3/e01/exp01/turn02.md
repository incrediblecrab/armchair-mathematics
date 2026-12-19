```python
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, zip_longest
from math import lcm
import numpy as np
from scipy.optimize import linprog

T = ((4, 3, 2, 1), (3, 3), (6, 4, 3, 2, 1))
B = {(p, q, j): ((1,)*p, (1,)*q, (2,)*j + (1,)*(p+q-2*j))
     for p in range(1, 5) for q in range(1, 5) for j in range(min(p, q)+1)}

def augmented(keys):
    return tuple(tuple(map(sum, zip_longest(part, *(B[key][s] for key in keys),
                                            fillvalue=0)))
                 for s, part in enumerate(T))

def base_lr(X):
    lam, mu, nu = X
    lam += (0,)*(len(nu)-len(lam))
    cells = [(i, j) for i in range(len(nu)) for j in range(nu[i], lam[i], -1)]
    used, tab = [0]*len(mu), {}
    def visit(s):
        if s == len(cells):
            return int(tuple(used) == mu)
        i, j = cells[s]
        lo = tab.get((i-1, j), -1) + 1
        hi = tab.get((i, j+1), len(mu)-1)
        ans = 0
        for t in range(lo, hi+1):
            if used[t] == mu[t] or (t and used[t] == used[t-1]):
                continue
            used[t] += 1
            tab[i, j] = t
            ans += visit(s+1)
            del tab[i, j]
            used[t] -= 1
        return ans
    return visit(0)

good = [key for key in B if base_lr(augmented((key,))) == 3]
recipes = {augmented((key,)): (key,) for key in good}
pairs = {augmented(keys): keys for keys in combinations_with_replacement(good, 2)}
recipes.update({X: keys for X, keys in pairs.items() if base_lr(X) == 3})
print("survivors by depth:", dict(Counter(map(len, recipes.values()))),
      "single-addition parameters:", good, flush=True)
assert Counter(map(len, recipes.values())) == {1: 13, 2: 88}

def integerize(values):
    f = [Fraction(float(x)).limit_denominator(100000) for x in values]
    d = lcm(*(x.denominator for x in f))
    return np.array([x.numerator*(d//x.denominator) for x in f], dtype=object), d

certs, failures = Counter(), Counter()
max_den = 1
for X, keys in recipes.items():
    n, k = len(X[2]), len(X[1])
    N = n*k
    e = np.eye(N, dtype=int).reshape(n, k, N)
    E = np.vstack((e.sum(axis=1), e.sum(axis=0)))
    G = list(-e.reshape(N, N))
    offsets = []
    for i in range(n):
        for t in range(1, k):
            # Reading-word ballot inequality, at the end of the run of t's.
            G.append(e[:i+1, t].sum(axis=0) - e[:i, t-1].sum(axis=0))
        if i:
            for t in range(k):
                # Last column holding a lower entry <= t must have upper entry < t,
                # or be inside the upper row's inner shape.
                offsets.append((len(G), i))
                G.append(e[i, :t+1].sum(axis=0) - e[i-1, :t].sum(axis=0))
    G = np.array(G)
    def rhs(P):
        lam, mu, nu = (np.array(part + (0,)*(size-len(part)), dtype=int)
                       for part, size in zip(P, (n, k, n)))
        b = np.zeros(len(G), dtype=int)
        for r, i in offsets:
            b[r] = lam[i-1]-lam[i]
        return b, np.r_[nu-lam, mu]

    bT, dT = rhs(T)
    bX, dX = rhs(X)
    h = np.zeros((n, k), dtype=int)
    for p, q, j in keys:
        for t, i in enumerate((*range(j), *range(p, p+q-j))):
            h[i, t] += 1
    h = h.ravel()
    target = bT + G @ h
    assert np.array_equal(dT + E @ h, dX) and np.all(target <= bX)

    # Prove Gx <= target on the entire real fiber Gx <= bX, Ex = dX.
    # HiGHS only proposes multipliers; every accepted bound is verified over Z.
    C = np.vstack((G, E)).astype(object)
    rhsX = np.r_[bX, dX].astype(object)
    for r in np.flatnonzero(target < bX):
        sol = linprog(-G[r], A_ub=G, b_ub=bX, A_eq=E, b_eq=dX,
                      bounds=(None, None), method="highs")
        assert sol.success, (X, r, sol.message)
        w, d = integerize(-np.r_[sol.ineqlin.marginals, sol.eqlin.marginals])
        assert all(w[:len(G)] >= 0) and np.array_equal(w @ C, d*G[r]), (X, r)
        if w @ rhsX <= d*int(target[r]):
            certs[len(keys)] += 1
            max_den = max(max_den, d)
        else:
            z, den = integerize(sol.x)
            assert all(G @ z <= den*bX) and np.array_equal(E @ z, den*dX)
            assert G[r] @ z > den*int(target[r])
            failures[len(keys)] += 1
            print("strict enlargement:", keys, X, "stretch", den,
                  "row-count witness", z.reshape(n, k).tolist(), flush=True)
            break

print("verified nontrivial bounds by depth:", dict(certs),
      "largest dual denominator:", max_den,
      "strict enlargements by depth:", dict(failures), flush=True)
```
