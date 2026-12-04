```python
from functools import lru_cache
from collections import Counter
from math import factorial, prod

def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for tail in partitions(n-a, a):
            yield (a,) + tail

def dominated(lam, mu):
    diff = 0
    for i, a in enumerate(lam):
        diff += (mu[i] if i < len(mu) else 0) - a
        if diff < 0:
            return False
    return True

@lru_cache(None)
def character(lam, rho):
    if not rho:
        return int(not lam)
    r, L = rho[0], len(lam)
    beta = tuple(w + L-1-i for i, w in enumerate(lam))
    val = 0
    for i, x in enumerate(beta):
        y = x-r
        if y < 0 or y in beta:
            continue
        moved = sorted(beta[:i] + (y,) + beta[i+1:], reverse=True)
        nu = tuple(b-(L-1-j) for j,b in enumerate(moved) if b > L-1-j)
        val += (-1)**sum(y < b < x for b in beta) * character(nu, rho[1:])
    return val

def weight_series(rho, k, T):
    w = [1] + [0]*T
    for a in rho:
        for i in range(T, a-1, -1):
            w[i] -= w[i-a]
        for i in range(k*a, T+1):
            w[i] += w[i-k*a]
    return w

def solve(mu, k, r):
    # Directly solve <P_mu,s_beta>_(q,q^k)=0 for beta<mu.
    n = sum(mu)
    hook = (r,) + (1,)*(n-r)
    A = [w-b + k*(1+sum(v >= b for v in mu[i+1:]))
         for i,w in enumerate(mu) for b in range(1,w+1)]
    D = sum(a-1 for a in A)
    T = D+2
    rho = list(partitions(n, n))
    lower = [s for s in rho if s != mu and dominated(s,mu)]
    target = lower.index(hook)
    X = [[(j,x) for j,p in enumerate(rho) if (x := character(s,p))]
         for s in lower]
    fac = factorial(n)
    sizes = [fac//prod(a**m*factorial(m) for a,m in Counter(p).items()) for p in rho]
    W = [weight_series(p,k,T) for p in rho]
    Y = [[character(mu,p)] for p in rho]
    assert sum(a*y[0]**2 for a,y in zip(sizes,Y)) == fac
    vtarget = [0]
    for d in range(1,T+1):
        # G(0)=I in the Schur basis. W_j[d] is the q^d part of
        # the power-sum norm in (2.1) divided by z_rho.
        corr = [size*sum(a*b for a,b in zip(w[d:0:-1],y))
                for size,w,y in zip(sizes,W,Y)]
        yd = [0]*len(rho)
        for i,row in enumerate(X):
            v,rem = divmod(-sum(x*corr[j] for j,x in row), fac)
            assert rem == 0
            if i == target:
                vtarget.append(v)
            if v:
                for j,x in row:
                    yd[j] += v*x
        for y,c in zip(Y,yd):
            y.append(c)
    for a in A:  # Multiply by C_mu/(1-q)^n from (1.1).
        old, vtarget = vtarget, []
        window = 0
        for d,c in enumerate(old):
            window += c - (old[d-a] if d >= a else 0)
            vtarget.append(window)
    assert vtarget[D+1:] == [0,0]
    P = vtarget[:D+1]
    assert P == P[::-1]
    nz = [i for i,c in enumerate(P) if c]
    print(mu, "k", k, "hook first part", r, "D", D,
          "support", (nz[0],nz[-1]), "positive", sum(c>0 for c in P),
          "negative", sum(c<0 for c in P), "center", P[D//2], flush=True)
    return P[nz[0]:nz[-1]+1]

def compact_certificate(p):
    # Strip q-integers, keeping only exact divisions with positive quotient.
    orig = p[:]
    factors = []
    for a in range(len(p),1,-1):
        while len(p) >= a:
            out = []
            for i,c in enumerate(p):
                out.append(c-(p[i-1] if i else 0)+(out[i-a] if i>=a else 0))
            if any(out[-(a-1):]) or min(out) < 0:
                break
            factors.append(a)
            p = out[:len(p)-a+1]
    assert p == p[::-1]
    print("q-integer factors", sorted(factors), "residual degree", len(p)-1,
          "residual first half", p[:(len(p)+1)//2], flush=True)
    for a in factors:
        s = [0]*(len(p)+a-1)
        for i,c in enumerate(p):
            for j in range(a):
                s[i+j] += c
        p = s
    assert p == orig

for k in (3,2,4):
    p = solve((k+2,k,k-1,1),k,4)
    if k==3:
        compact_certificate(p)
for h in (0,1,2):
    solve((6,)+(3,)*h+(2,1),3,5)
compact_certificate(solve((7,4,3,2,1),4,6))
```
