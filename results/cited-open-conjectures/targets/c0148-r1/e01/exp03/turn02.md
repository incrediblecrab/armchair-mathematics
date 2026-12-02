```python
from functools import cache
from itertools import accumulate
from collections import Counter
from math import comb, factorial, prod
import sympy as S

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((a,) + p for a in range(min(n, cap), 0, -1)
                 for p in parts(n-a, a))

@cache
def chi(lam, rho):
    if not rho:
        return int(not lam)
    r, d = rho[0], len(lam)
    B = tuple(a+d-1-i for i, a in enumerate(lam))
    v = 0
    for i, b in enumerate(B):
        if b-r < 0 or b-r in B:
            continue
        C = sorted(B[:i] + (b-r,) + B[i+1:], reverse=True)
        nu = tuple(c-d+1+j for j, c in enumerate(C) if c-d+1+j > 0)
        v += (-1)**sum(b-r < c < b for c in B) * chi(nu, rho[1:])
    return v

def differences(values):
    row, first = list(values), []
    while row:
        first.append(row[0])
        row = [b-a for a, b in zip(row, row[1:])]
    return first

@cache
def p_to_m(rho, nu):
    if not rho:
        return int(not nu)
    r = rho[0]
    return sum(p_to_m(rho[1:], tuple(sorted(
        nu[:i] + nu[i+1:] + ((a-r,) if a > r else ()), reverse=True)))
        for i, a in enumerate(nu) if a >= r)

def check_exceptional(mu, P, exceptional):
    # For m=1 compute the full numerator Htilde_mu[(q-1)X;q,q],
    # not just another point evaluation. Encode q-polynomials in base B > n!.
    cells = [(i,j) for i,a in enumerate(mu) for j in range(a)]
    n = len(cells)
    arm = [mu[i]-j-1 for i,j in cells]
    lp = [1+sum(a > j for a in mu[i+1:]) for i,j in cells]
    south = [1 << cells.index((i-1,j)) if i else 0 for i,j in cells]
    atk = [sum(1 << v for v,(k,l) in enumerate(cells)
               if (k == i and l > j) or (k == i-1 and l < j))
           for i,j in cells]
    bits = factorial(n).bit_length()
    A = sum(arm)
    D = A + sum(i*a for i,a in enumerate(mu))

    @cache
    def shift(R, U):
        if not U:
            return 0
        b = U & -U
        i = b.bit_length()-1
        # The arm offset is removed after summing all fillings.
        return (shift(R, U^b) + arm[i] + (atk[i]&R).bit_count()
                + (lp[i]-arm[i] if south[i]&R else 0))

    @cache
    def fill(mask, nu):
        if not nu:
            return 1
        U, total = mask, 0
        while U:
            if U.bit_count() == nu[-1]:
                R = mask ^ U
                total += fill(R, nu[:-1]) << (bits*shift(R,U))
            U = (U-1) & mask
        return total

    rows = []
    for nu in P:
        x = fill((1 << n)-1, nu)
        assert x % (1 << (bits*A)) == 0
        x >>= bits*A
        assert x >> (bits*(D+1)) == 0
        row = [(x >> (bits*d)) % (1 << bits) for d in range(D+1)]
        assert sum(row) == factorial(n)//prod(factorial(a) for a in nu)
        rows.append(row)
    power = S.Matrix([[p_to_m(rho,nu) for rho in P] for nu in P]).inv()*S.Matrix(rows)
    q = S.Symbol("q")
    terms = [prod(q**a-1 for a in rho) *
             sum(power[j,d]*q**d for d in range(D+1)) for j,rho in enumerate(P)]
    for lam in exceptional:
        numerator = S.Poly(sum(chi(lam,rho)*v for rho,v in zip(P,terms)),q)
        print("m=1 full Schur numerator:", mu, lam, numerator.as_expr(), flush=True)

for r in range(4):
    mu = (3,3,2)+(1,)*r
    n = sum(mu)
    P = parts(n,n)
    pref = tuple(accumulate(mu+(0,)*(n-len(mu))))
    ideal = [p for p in P if all(a <= b for a,b in zip(accumulate(p),pref))]
    X = S.Matrix([[chi(p,rho) for rho in P] for p in ideal])
    z = [prod(a**k*factorial(k) for a,k in Counter(rho).items()) for rho in P]
    hooks = [(a-j-1, 1+sum(b>j for b in mu[i+1:]))
             for i,a in enumerate(mu) for j in range(a)]
    samples = []
    for j in range(1,n+2):
        G = X*S.diag(*(factorial(n)//v*j**(n-len(p)) for p,v in zip(P,z)))*X.T
        c = S.Matrix([1]).col_join(-G[1:,1:].inv()*G[1:,:1])
        c *= (-1)**n*prod(a+j*b for a,b in hooks)
        assert all(v.is_Integer for v in c)
        samples.append(list(map(int,c)))

    # L(2+h) = sum_d binom(h,d) Delta^d L(2).
    # If all these differences are nonnegative and L(2)>0, this excludes
    # zeros for every integer m>=2, not just the finite search range.
    newton, exceptional = [], []
    for p, values in zip(ideal, zip(*samples)):
        d = differences(values)
        def L(m):
            return sum((-1)**i*comb(m+i,i)*v for i,v in enumerate(d))
        assert L(1) >= 0
        if L(1) == 0:
            exceptional.append(p)
        newton.append(differences(L(m) for m in range(2,n+3)))
    print("mu", mu, "m=1 zeros within dominance ideal", exceptional,
          "min L(2)", min(d[0] for d in newton),
          "min forward difference of orders 1..n at 2",
          min(v for d in newton for v in d[1:]), flush=True)
    if exceptional:
        check_exceptional(mu, P, exceptional)
```
