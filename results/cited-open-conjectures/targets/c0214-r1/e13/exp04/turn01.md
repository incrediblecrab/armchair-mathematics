```python
from math import comb, factorial, lcm
from fractions import Fraction
from functools import cache
import sympy as sp

seed = (23,20,19,15,14,13,9,8,7,3,2,1)
mu = (14,13,12,11,10,9,8)
p, x = sp.symbols("p x")

def paths(dx, dy):
    return comb(dx + dy, dx) if min(dx, dy) >= 0 else 0

def pf(M):
    A = [r[:] for r in M]
    n, sign, prev = len(A), 1, 1
    for i in range(0, n-2, 2):
        j = next((j for j in range(i+1, n) if A[i][j]), None)
        if j is None:
            return 0
        if j != i+1:
            A[j], A[i+1] = A[i+1], A[j]
            for r in A:
                r[j], r[i+1] = r[i+1], r[j]
            sign = -sign
        v, r, s = A[i][i+1], A[i], A[i+1]
        for j in range(i+2, n):
            for k in range(j+1, n):
                w = (v*A[j][k] - r[j]*s[k] + r[k]*s[j]) // prev
                A[j][k], A[k][j] = w, -w
        prev = v
    return sign*A[-2][-1] if n else 1

def counts(lam, t, last_arm):
    # A cell in row i contributes an east step at height entry+i.
    # Fixed sources: (mu_i,i). Free diagonal sources: (1,a), after
    # their first east step. Endpoints: (lambda_j,t+j-1).
    n, s = len(lam), len(mu)
    dummy = (n-s) % 2
    ends = list(range(2, n+1))
    heights = list(range(s+1, t+n))
    U = [[paths(lam[j-1]-1, t+j-1-a) for j in ends] + [0]*dummy
         for a in heights]
    if dummy:
        U.append([0]*len(ends) + [1])
    q = len(ends) + dummy
    totals = [sum(u[j] for u in U) for j in range(q)]
    prefix = [0]*q
    W = []
    for u in U:
        W.append([totals[j]-u[j]-2*prefix[j] for j in range(q)])
        prefix = [a+b for a,b in zip(prefix,u)]

    # Minor summation: each even principal Pfaffian of the free-source
    # sign matrix (ones strictly above diagonal) is one.
    N = s+q
    M = [[0]*N for _ in range(N)]
    for i, v in enumerate(mu, 1):
        for k, j in enumerate(ends, s):
            z = paths(lam[j-1]-v, t+j-1-i)
            M[i-1][k], M[k][i-1] = z, -z
    for i in range(q):
        for j in range(i+1, q):
            z = sum(u[i]*w[j] for u,w in zip(U,W))
            M[s+i][s+j], M[s+j][s+i] = z, -z

    # Expand along endpoint 1; its cofactors do not depend on arm length.
    cof = []
    for k in range(N):
        minor = [r[:k]+r[k+1:] for i,r in enumerate(M) if i != k]
        cof.append((-1)**(s*(s+1)//2+k) * pf(minor))
    weights = [(a, sum(b*c for b,c in zip(w,cof[s:])))
               for a,w in zip(heights,W) if a <= t]
    return [
        sum(-cof[i-1]*paths(lam[0]+arm-v, t-i)
            for i,v in enumerate(mu,1))
        + sum(w*paths(lam[0]+arm-1,t-a) for a,w in weights)
        for arm in range(last_arm+1)
    ]

def direct_three(lam):
    # Two nested sublevel ideals, enumerated by their strict row lengths.
    lo = mu + (0,)*(len(lam)-len(mu))
    @cache
    def rec(i, a, b):
        if i == len(lam):
            return 1
        return sum(rec(i+1,u,v)
                   for u in range(lo[i],min(lam[i],max(0,a-1))+1)
                   for v in range(u,min(lam[i],max(0,b-1))+1))
    return rec(0,lam[0]+1,lam[0]+1)

for S in [(10,), (4,10), (7,10), (4,7,10)]:
    lam = tuple(v + int(i in S or i-1 in S) for i,v in enumerate(seed,1))
    m = sum(lam)-sum(mu)
    last = m+1
    V = [None] + [counts(lam,t,last) for t in range(1,m+last+1)]
    assert V[1] == [1]*(last+1)
    for a in (0,1,last):
        assert V[3][a] == direct_three((lam[0]+a,)+lam[1:])

    moments, values = [], []
    for a in range(last+1):
        n = m+a
        den = lcm(*range(1,n+1))
        # Derivative at zero by Lagrange interpolation at 0,...,n.
        L = Fraction(sum((-1)**(k-1)*comb(n,k)*(den//k)*V[k][a]
                         for k in range(1,n+1)),den)
        moments.append(L)
        z = L * (factorial(a+m)//factorial(a))
        assert z.denominator == 1
        values.append(z.numerator)

    # deg K <= m-1, so L(p)*(p+1)...(p+m) has degree <= m-1.
    # Two surplus moments independently check this interpolation.
    dif = []
    while values:
        dif.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    assert dif[m:] == [0,0]
    h = []
    for j in range(m):
        z = sum((-1)**k*comb(j+k,k)*c for k,c in enumerate(dif[:m]))
        divisor = (-1)**j*factorial(j)*factorial(m-1-j)
        assert z % divisor == 0
        h.append(z//divisor)
    while h and h[-1] == 0:
        h.pop()
    assert h
    d = len(h)-1
    for a,L in enumerate(moments):
        assert L == sum(Fraction(c,a+j+1) for j,c in enumerate(h))

    D = sp.Poly(sp.prod(p+j+1 for j in range(d+1)),p)
    N = sum((c*D.exquo(sp.Poly(p+j+1,p)) for j,c in enumerate(h) if c),
            sp.Poly(0,p))
    intervals = N.intervals(eps=sp.Rational(1,8))
    # Between isolated roots the sign is constant. Include both integers
    # neighboring each isolator and the integer following an exact root.
    probes = {0}
    for (a,b),mult in intervals:
        probes.update(k for k in range(int(sp.floor(a))-1,int(sp.ceiling(b))+2)
                      if k >= 0)
    neg = [a for a in sorted(probes) if N.eval(a)<0]
    B = [sum(comb(d-i,j-i)*h[i] for i in range(j+1)) for j in range(d+1)]
    print("S",S,"lambda",lam,"cells",m,"Omega(3)",V[3][0],flush=True)
    print("kernel degree",d,"nonzero Bernstein (j,B_j)",
          [(j,c) for j,c in enumerate(B) if c])
    print("L(0)",moments[0],"L(1)",moments[1])
    print("L(p) reduced",sp.factor(sp.cancel(N.as_expr()/D.as_expr())))
    print("cleared numerator real-root isolators",intervals)
    print("negative integer probes",neg,flush=True)
    if neg:
        a = neg[0]
        print("COUNTEREXAMPLE",(lam[0]+a,)+lam[1:],mu,
              "p",a,"linear coefficient",sum(Fraction(c,a+j+1)
                                               for j,c in enumerate(h)),flush=True)
```
