```python
from fractions import Fraction as Q
from math import isqrt

M = 10**8
def down(x):
    return Q((x*M).__floor__(), M)
def up(x):
    return -down(-x)
def sqrtlo(x):
    return Q(isqrt((x*M*M).__floor__()), M)
def sqrthi(x):
    y = sqrtlo(x)
    return y if y*y == x else y + Q(1,M)

def certificate(K):
    # Uniformly for L >= K, in a smallest strict counterexample.
    h = sqrthi(Q(2,K))
    r = 1-h                         # t/L >= r
    w, U = 1+r*r, 2+Q(2,K)         # w <= 2m/L^2 <= U
    delta_max = 4+2*(h+Q(1,K))/r   # from (A^3)_vv
    b = Q(0)                        # lower bound on mean degree / L
    for _ in range(40):
        p = down(r*r/(4*delta_max))
        if not p:
            return None
        # f bounds the OFF-diagonal Frobenius energy divided by L^3:
        # total <= 2(1+h)^2; diagonal >= (2m/L^2)*b.
        f = 2*(1+h)**2-w*b
        g = f/(K*w)                 # n >= K*w
        # s = mean (1-d/L)_+; Cauchy gives s^2 <= g*(1+s/p)
        # since 1/x <= 1+(1-x)/p for p <= x <= 1.
        s = (g/p+sqrthi((g/p)**2+4*g))/2
        b1 = max(b, down(1-s))
        D1 = min(delta_max, up(U/b1)) if b1 else delta_max
        if (b1,D1) == (b,delta_max):
            break
        b,delta_max = b1,D1
    if not b:
        return None
    p = down(r*r/(4*delta_max))
    f = 2*(1+h)**2-w*b
    N = up(U/b)                     # n/L <= N
    best = None
    for j in range(10,96):
        q = Q(j,100)
        if not p < q < b:
            continue
        # Each exceptional vertex spends >= min{x(1-x)^2:p<=x<=q}.
        k = (f/min(p*(1-p)**2, q*(1-q)**2)).__floor__()
        mixed = min(Q(1), Q(k,K)/q)
        # Charge squared differences centered at 1/sqrt(mean degree).
        # Bulk-bulk multiplier 2; exceptional-exceptional multiplier 1
        # (both centered deviations have the same sign).
        # Mixed multipliers: 1+eta at exceptional, 1+1/eta at bulk.
        cb = 4*b*(sqrtlo(b)+sqrtlo(q))**2/N**2
        ce = 4*b*(sqrtlo(b)+sqrtlo(p))**2/N**2
        if cb <= 2 or ce <= 1:
            continue
        eta_min = mixed/(cb-2+mixed)
        eta_max = min(Q(1),ce-1)
        if eta_min <= eta_max:
            eta = up((eta_min+eta_max)/2)
            if eta > eta_max or not eta:
                continue
            bulk = up(2*(2+(1/eta-1)*mixed)/cb)
            exc = up(2*(1+eta)/ce)
            assert max(bulk,exc) <= 2
            row = (max(bulk,exc),q,k,eta,bulk,exc)
            if best is None or row < best:
                best = row
    if best:
        return dict(K=K, mean_min=b, degree_min=p, n_over_L=N,
                    offdiag_max=up(f), q=best[1], exceptional_count=best[2],
                    eta=best[3], bulk_coeff=best[4], exceptional_coeff=best[5])

lo, hi = 3, 100000
assert certificate(hi)
while hi-lo > 1:
    mid = (lo+hi)//2
    if certificate(mid):
        hi = mid
    else:
        lo = mid
for K in (hi-1, hi, 2*hi, 100000):
    ans = certificate(K)
    print("L >=",K,":", {k:str(v) for k,v in ans.items()} if ans else "not certified")
```
