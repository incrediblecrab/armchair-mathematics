```python
from collections import defaultdict
from functools import cache
from math import prod
from sympy import ZZ
from sympy.polys.rings import ring

R, q = ring("q", ZZ)

@cache
def br(m):
    return sum((q**i for i in range(m)), R.zero)

@cache
def lr(outer, inner, weight):
    if len(outer) - len(inner) > len(weight):
        return 0
    pad = inner + (0,) * (len(outer) - len(inner))
    cells = [(i, j) for i, width in enumerate(outer)
             for j in range(width - 1, pad[i] - 1, -1)]
    index = {cell: t for t, cell in enumerate(cells)}
    bounds = [(index.get((i-1, j), -1), index.get((i, j+1), -1))
              for i, j in cells]
    entry = [0] * len(cells)
    used = [0] * len(weight)

    def visit(t):
        if t == len(cells):
            return 1
        up, right = bounds[t]
        lo = entry[up] + 1 if up >= 0 else 0
        hi = entry[right] if right >= 0 else len(weight) - 1
        count = 0
        for v in range(lo, hi + 1):
            if used[v] == weight[v] or (v and used[v] == used[v-1]):
                continue
            entry[t] = v
            used[v] += 1
            count += visit(t + 1)
            used[v] -= 1
        return count

    return visit(0)

def B(lam, rho):
    # Both LR inputs must be contained in both outer shapes.
    x, y, z = map(min, zip(lam, rho))
    by_size = defaultdict(list)
    for i in range(x + 1):
        for j in range(min(i, y) + 1):
            for k in range(min(j, z) + 1):
                p = tuple(v for v in (i, j, k) if v)
                by_size[i+j+k].append(p)
    n = sum(lam)
    ans = R.zero
    for d, betas in list(by_size.items()):
        coeff = 0
        for beta in betas:
            for alpha in by_size.get(n-d, ()):
                c = lr(lam, alpha, beta)
                if c:
                    coeff += c * lr(rho, alpha, beta)
        ans += coeff * q**d
    return ans

@cache
def cell_products(N):
    mu = (N, 3, 2)
    factors = [w-j + 2*sum(v > j for v in mu[i+1:])
               for i, w in enumerate(mu) for j in range(w)]
    E = prod(map(br, factors), start=R.one)
    factors.remove(N)
    return E, prod(map(br, factors), start=R.one)

seed = (13, 5)
pairs = [seed] + [(N, a) for N in range(6, 23)
                  for a in range(2, (N+1)//2 + 1) if (N, a) != seed]
positive_terms = 0
for N, a in pairs:
    lam = (N+1-a, a, 1, 1, 1, 1)
    U, V = (B(lam, rho) for rho in ((N, 3, 2), (N+1, 2, 2)))
    E, Eomit = cell_products(N)
    rhs = E * (br(N)*U - q*br(N-2)*V)
    Q, rem = rhs.div(br(N))
    assert not rem and br(N)*Q == rhs
    h = N+2-2*a
    assert U == q**(a+1)*br(3)*br(h) and V == q**(a+2)*br(h)
    assert Q == q**(a+1)*br(h)*br(2)*br(N+1)*Eomit
    coeff = {d: int(v) for (d,), v in Q.items()}
    neg = [(d, v) for d, v in coeff.items() if v < 0]
    if neg:
        print("NEGATIVE", N, a, sorted(neg)[0], flush=True)
        break
    lo, hi = min(coeff), max(coeff)
    assert len(coeff) == hi-lo+1
    positive_terms += len(coeff)
    if (N, a) == seed:
        print("seed B_mu:", U, "B_nu:", V)
        print("seed Q: support, endpoint coefficients, Q(1):",
              (lo, hi), (coeff[lo], coeff[hi]), sum(coeff.values()), flush=True)
else:
    print("N=6..22, all admissible a:", len(pairs), "pairs;",
          positive_terms, "positive coefficients; all exact identities passed")
```
