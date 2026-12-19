```python
from math import comb, factorial, prod
import sys
sys.set_int_max_str_digits(0)

def det(A):
    A = [row[:] for row in A]
    n, sign, den = len(A), 1, 1
    for j in range(n - 1):
        if not A[j][j]:
            p = next((p for p in range(j+1, n) if A[p][j]), None)
            if p is None:
                return 0
            A[p], A[j] = A[j], A[p]
            sign = -sign
        pivot = A[j][j]
        for i in range(j+1, n):
            for k in range(j+1, n):
                A[i][k] = (A[i][k]*pivot - A[i][j]*A[j][k]) // den
        den = pivot
    return sign*A[-1][-1]

def gamma_from_values(values):
    f = values[:]
    newton = []
    fac = 1
    while f:
        c, rem = divmod(f[0], fac)
        assert rem == 0
        newton.append(c)
        f = [y-x for x,y in zip(f, f[1:])]
        fac *= len(newton)
    g = [newton[-1]]
    for j in range(len(newton)-2, -1, -1):
        g = [newton[j]-j*g[0]] + [x-j*y for x,y in zip(g,g[1:])] + g[-1:]
    return g

def ordinary_half(g, D):
    d = D//2
    p = [0]*(d+1)
    for j,c in enumerate(g):
        b, n = 1, D-2*j
        for i in range(d-j+1):
            p[j+i] += c*b
            b = b*(n-i)//(i+1)
    return p

def independent_check(u,v,r,s,k,D):
    N = s+(u+v)*(r-1)
    # Every signed coefficient has absolute value <= r! (N+1)^D.
    B = 1 << ((factorial(r)*(N+1)**D).bit_length()+2)
    m = {n:prod(h+(n+1-h)*B for h in range(1,n+1))
         for n in {s+u*i+v*j for i in range(r) for j in range(r)}}
    val = det([[m[s+u*i+v*j] for j in range(r)] for i in range(r)])
    bk = B**k
    digit = ((val+bk//2)//bk) % B
    return digit if digit < B//2 else digit-B

def scan(u,v,ranks,shifts):
    L = u+v
    targets = {(r,s):r*s+L*r*(r-1)//2 for r in ranks for s in shifts}
    R = max(ranks)
    N = max(shifts)+L*(R-1)
    values = {key:[] for key in targets}
    ones = [1]*(N+1)
    # Normalize a+b=1, z=ab. Paired factors h and n+1-h have
    # product h*(n+1-h) + (n+1-2*h)^2*z in this normalization.
    pairs = [[(h*(n+1-h),(n+1-2*h)**2) for h in range(1,n//2+1)]
             for n in range(N+1)]
    for z in range(max(targets.values())//2+1):
        m = [((n+1)//2 if n%2 else 1)*prod(c+b*z for c,b in row)
             for n,row in enumerate(pairs)]
        old, cur = ones, m
        for r in range(2,R+1):
            nxt = []
            for s in range(len(cur)-L):
                den = old[s+L]
                if den:
                    num = cur[s]*cur[s+L]-cur[s+u]*cur[s+v]
                    q, rem = divmod(num,den)
                    assert rem == 0
                else:
                    q = det([[m[s+u*i+v*j] for j in range(r)] for i in range(r)])
                nxt.append(q)
            old, cur = cur, nxt
            if r in ranks:
                for s in shifts:
                    if z <= targets[r,s]//2:
                        values[r,s].append(cur[s])
    tested = zeros = drops = 0
    unit = [(n+1)**n for n in range(N+1)]
    for (r,s),D in targets.items():
        g = gamma_from_values(values[r,s])
        p = ordinary_half(g,D)
        full_sum = 2*sum(p) - (p[-1] if D%2 == 0 else 0)
        assert full_sum == det([[unit[s+u*i+v*j] for j in range(r)] for i in range(r)])
        for k,x in enumerate(p):
            if x < 0:
                assert independent_check(u,v,r,s,k,D) == x
                print("NEGATIVE (u,v,r,s,k), D, coefficient:", (u,v,r,s,k), D, x, flush=True)
                raise SystemExit
        tested += len(p)
        zeros += p.count(0)
        drops += sum(x>y for x,y in zip(p,p[1:]))
        if (u,v,r,s) in {(1,1,6,0),(1,2,5,1),(3,3,10,1)}:
            print("ordinary sample (u,v,r,s,k), coefficient:",
                  (u,v,r,s,D//2), p[-1], flush=True)
    print("full scan (u,v), ranks, shifts; minors, half-coefficients, zeros, drops:",
          (u,v),list(ranks),list(shifts),len(targets),tested,zeros,drops,flush=True)

scan(1,1,range(2,19),(0,1,5,12))
scan(1,2,range(2,15),(0,1,5,12,25))
scan(3,3,(2,6,10,14),(1,3,7,11))
```
