```python
from itertools import product, permutations, combinations, accumulate
from functools import cache
from math import comb, prod
import sympy as sp
from sympy.polys.rings import ring

R, q, t = ring("q,t", sp.ZZ)
Q, T = q.as_expr(), t.as_expr()
rho = (3, 2, 1, 0)
edges = tuple(combinations(range(4), 2))

def sign(p):
    return (-1)**sum(p[i] > p[j] for i, j in edges)

weyl = [(p, sign(p)) for p in permutations(range(4))]

def dominates(a, b):
    return all(x >= y for x, y in zip(accumulate(a), accumulate(b)))

@cache
def flow(h, cuts, kostant):
    if min(cuts) < 0:
        return R.zero
    if h == len(edges):
        return R.one if not any(cuts) else R.zero
    i, j = edges[h]
    ans = R.zero
    for a in range(min(cuts[i:j]) + 1):
        rem = tuple(v - a if i <= r < j else v for r, v in enumerate(cuts))
        w = t**a if kostant or a == 0 else (t-1)*t**(a-1)
        ans = ans + w*flow(h+1, rem, kostant)
    return ans

def cuts(a, b):
    return tuple(accumulate(x-y for x, y in zip(a, b)))[:3]

def experiment(lam, mu):
    n = sum(lam)
    lam = lam + (0,)*(4-len(lam))
    interval = sorted((b for b in product(range(lam[0]+1), repeat=4)
                       if sum(b) == n and b == tuple(sorted(b, reverse=True))
                       and dominates(lam, b) and dominates(b, mu)), reverse=True)
    c = prod((1-q**(v-j)*t**(1+sum(w >= j for w in lam[i+1:]))
              for i, v in enumerate(lam) for j in range(1, v+1)), start=R.one)

    def eigen(b):
        return sum(q**v*t**r for v, r in zip(b, rho))

    # J = sum_b U[b] m_b. With V the Vandermonde,
    # V D m_b = sum_i (T_{t,i} V)(T_{q,i} m_b).
    # Extract z^(eta+rho) in V(D-eigen(lam))J, top to bottom.
    U = {lam: c}
    E = eigen(lam)
    for eta in interval[1:]:
        rhs = R.zero
        for p, s in weyl:
            u = tuple(rho[j] for j in p)
            g = tuple(v+r-a for v, r, a in zip(eta, rho, u))
            b = tuple(sorted(g, reverse=True))
            if b in U:
                rhs = rhs + s*U[b]*(sum(q**v*t**a for v, a in zip(g, u))-E)
        U[eta] = rhs.exquo(E-eigen(eta))

    # Equation (4.2): move a units from i to j with weight
    # (t-1)t^(a-1) for a>0, weight 1 for a=0.
    N = sum((v*sum(flow(0, cuts(g, mu), False)
                   for g in set(permutations(b))) for b, v in U.items()), R.zero)
    expr = N.as_expr()
    assert expr.subs(Q, 0) == 0

    # Independent diagonal specialization: J(t,t)=c(t,t)s_lam.
    # The Weyl numerator cancels the numerator of Delta in (4.2).
    lr = tuple(v+r for v, r in zip(lam, rho))
    K = sum(s*flow(0, cuts(tuple(lr[p[i]]-rho[i] for i in range(4)), mu), True)
            for p, s in weyl)
    assert sp.expand(expr.subs(Q, T) - c.as_expr().subs(Q, T)*K.as_expr()) == 0

    C = {(i,j): int(v) for (i,j),v in N.items() if v}
    L = max(11, 1+max(j for i,j in C))
    print("\npair:", lam, mu, "N terms:", len(C), "L:", L, flush=True)
    print("N factored:", sp.factor(expr), flush=True)
    for k in (11, L, 2*L, 4*L):
        A = [0]*(1+max(k*i+j for i,j in C))
        for (i,j), v in C.items():
            A[k*i+j] += v
        while A and A[-1] == 0:
            A.pop()
        for _ in range(n):
            A = list(accumulate(A))
            assert A.pop() == 0, "nonzero remainder at t=1"
        lo = next(d for d,v in enumerate(A) if v)
        neg = [d for d,v in enumerate(A) if v < 0]
        print("k, support hull, min on hull, max, negative count:",
              k, (lo,len(A)-1), min(A[lo:]), max(A), len(neg))
        if neg:
            d = neg[0]
            terms = [(i,j,v,comb(n-1+d-k*i-j,n-1)) for (i,j),v in sorted(C.items())
                     if k*i+j <= d]
            assert sum(v*b for i,j,v,b in terms) == A[d]
            print("certificate: d, coefficient, (i,j,c_ij,binomial):", d,A[d],terms)

experiment((4,3,1), (3,2,2,1))
experiment((5,3,1), (3,3,2,1))
```
