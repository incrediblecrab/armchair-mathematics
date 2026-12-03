```python
from itertools import accumulate, product
from math import comb, factorial
from fractions import Fraction

LIMIT = 180

def shape(h, n):
    if h == 0:
        mu = tuple(range(2*n, 0, -2))
        return (2*n+2, 2*n+1) + mu, mu
    return (tuple(1+j*h for j in range(n+1, -1, -1)),
            tuple(1+j*h for j in range(n-1, -1, -1)))

def size(h, n):
    return 4*n+3 if h == 0 else (2*n+1)*h+2

def direct(h, n, t):
    # Build actual shifted cells; enforce every horizontal and vertical edge.
    lam, mu = shape(h, n)
    diag = {}
    for i, length in enumerate(lam):
        for d in range(mu[i] if i < len(mu) else 0, length):
            diag.setdefault(d, []).append((i, i+d))
    prev, dp = [], {(): 1}
    for _, cells in sorted(diag.items()):
        right = [(a,b) for a,(i,j) in enumerate(prev)
                 for b,c in enumerate(cells) if c == (i,j+1)]
        above = [(a,b) for a,(i,j) in enumerate(prev)
                 for b,c in enumerate(cells) if c == (i-1,j)]
        nxt = {}
        for v in product(range(t), repeat=len(cells)):
            nxt[v] = sum(count for u,count in dp.items()
                         if all(u[a] <= v[b] for a,b in right)
                         and all(v[b] <= u[a] for a,b in above))
        prev, dp = cells, nxt
    return sum(dp.values())

def prefix(v):
    return list(accumulate(v))

def suffix(v):
    return list(accumulate(reversed(v)))[::-1]

def minor_sum(u, v):
    su = sv = ans = 0
    for a,b in zip(u,v):
        ans += su*b - sv*a
        su += a
        sv += b
    return ans

def evaluate_group(h, ns):
    vals = {n: [] for n in ns}
    for t in range(size(h, ns[-1])+2):
        ones = [1]*(t+1)
        if h == 0:
            u, v = ones, list(range(t+1))
        else:
            u, v = [comb(t+h-1-p,h) for p in range(t+1)], ones
        for n in ns:
            if h == 0:
                u, v = suffix(prefix(u)), suffix(prefix(v))
            else:
                for _ in range(h-1):
                    u, v = suffix(u), suffix(v)
                u, v = prefix(u), prefix(v)
            if t <= size(h,n)+1:
                vals[n].append(minor_sum(u,v))
    return vals

def coefficients(values, N):
    # Return integer coefficients of N! P(t), in ascending degree.
    f = values[:N+1]
    scale = factorial(N)
    newton = []
    for k in range(N+1):
        newton.append(f[0]*scale)
        f = [y-x for x,y in zip(f,f[1:])]
        if k < N:
            scale //= k+1
    c = [newton[-1]]
    for k in range(N-1,-1,-1):
        c = [newton[k]-k*c[0]] + [x-k*y for x,y in zip(c,c[1:])] + [c[-1]]
    check = 0
    for x in reversed(c):
        check = check*(N+1)+x
    assert check == factorial(N)*values[N+1]
    assert c[0] == 0 and c[-1] > 0 and sum(c) == factorial(N)
    return c

hits = []
tested = terms = zeros = 0
for h in [0] + list(range(2,(LIMIT-2)//3+1)):
    ns = []
    while size(h,len(ns)+1) <= LIMIT:
        ns.append(len(ns)+1)
    vals = evaluate_group(h,ns)
    for n in ns:
        N = size(h,n)
        lam, mu = shape(h,n)
        assert sum(lam)-sum(mu) == N
        if n <= 2 and h in (0,2,3,4):
            ts = range(N+2) if n == 1 and h in (0,2) else range(4)
            assert all(direct(h,n,t) == vals[n][t] for t in ts), (h,n)
        c = coefficients(vals[n],N)
        den = factorial(N)
        neg = [k for k,x in enumerate(c) if x < 0]
        if neg:
            hits.append((N,h,n,neg,Fraction(c[neg[0]],den)))
        tested += 1
        terms += N
        zeros += c[1:].count(0)
        if n == 1 and h in (0,2):
            print("initial h,n,N; counts; scaled coefficients; linear:",
                  h,n,N,vals[n],c,Fraction(c[1],den),flush=True)
        if n in (2,3,4) and h in (0,2,3):
            print("trend h,n,linear,quadratic:",h,n,Fraction(c[1],den),
                  Fraction(c[2],den),flush=True)
print("bound, shapes, positive-degree terms, zero terms, shapes with negatives:",
      LIMIT,tested,terms,zeros,len(hits))
for N,h,n,neg,coeff in sorted(hits)[:8]:
    print("NEGATIVE: N,h,n,lambda,mu,degrees,first coefficient:",
          N,h,n,*shape(h,n),neg,coeff)
```
