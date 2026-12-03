```python
from math import prod, factorial
from operator import sub
import sys
sys.set_int_max_str_digits(0)

def moment_at(n, t):
    return prod(range(1 + n*t, n + t + (1-t), 1-t)) if t != 1 else (n+1)**n

def determinant(A):
    A = [row[:] for row in A]
    sign, den = 1, 1
    for j in range(len(A)-1):
        if not A[j][j]:
            pivot = next((i for i in range(j+1, len(A)) if A[i][j]), None)
            if pivot is None:
                return 0
            A[j], A[pivot] = A[pivot], A[j]
            sign = -sign
        for i in range(j+1, len(A)):
            for k in range(j+1, len(A)):
                A[i][k], rem = divmod(A[i][k]*A[j][j] - A[i][j]*A[j][k], den)
                assert not rem
        den = A[j][j]
    return sign*A[-1][-1]

def half_from_integer_values(f):
    D = len(f)-1
    K = D//2
    newton, fac = [], 1
    for j in range(D+1):
        c, rem = divmod(f[0], fac)
        assert not rem
        newton.append(c)
        f = list(map(sub, f[1:], f))
        fac *= j+1
    p = [newton[-1]]
    for j in reversed(range(D)):
        q = [newton[j]-j*p[0]] + [x-j*y for x,y in zip(p,p[1:])]
        if len(p) <= K:
            q.append(p[-1])
        p = q
    return p

def moment_poly(n):
    p = [1]
    for h in range(1,n+1):
        b = n+1-h
        p = [h*p[0]] + [b*x+h*y for x,y in zip(p,p[1:])] + [b*p[-1]]
    return p

def scan(s,R):
    u,v = 1,2
    L = u+v
    degrees = {r:r*s+L*r*(r-1)//2 for r in range(2,R+1)}
    samples = {r:[] for r in degrees}
    N = s+L*(R-1)
    for t in range(degrees[R]+1):
        cur = [moment_at(n,t) for n in range(s,N+1)]
        prev = [1]*len(cur)
        for r,D in degrees.items():
            nxt = []
            for i in range(len(cur)-L):
                num = cur[i]*cur[i+L] - cur[i+u]*cur[i+v]
                den = prev[i+L]
                assert den > 0
                if den == 1:
                    nxt.append(num)
                else:
                    q,rem = divmod(num,den)
                    assert not rem
                    nxt.append(q)
            if t <= D:
                samples[r].append(nxt[0])
            prev,cur = cur,nxt
    total = zeros = drops = 0
    for r,D in degrees.items():
        p = half_from_integer_values(samples.pop(r))
        assert p[0] == 2**(r*(r-1)//2)*prod(factorial(i)*factorial(s+2*i) for i in range(r))
        full = p + (p[::-1] if D%2 else p[-2::-1])
        # Check the whole reconstructed polynomial at a point outside the interpolation grid.
        x = 0
        for c in reversed(full):
            x = -2*x+c
        assert x == determinant([[moment_at(s+i+2*j,-2) for j in range(r)] for i in range(r)])
        for k,c in enumerate(p):
            if c < 0:
                print("NEGATIVE (u,v,r,s,k), D, coefficient:", (u,v,r,s,k),D,c,flush=True)
                raise SystemExit
        total += len(p)
        zeros += p.count(0)
        drops += sum(a>b for a,b in zip(p,p[1:]))
        if r == 2:
            k = D//2
            a,b = moment_poly(s),moment_poly(s+3)
            positive_product = sum(c*b[k-i] for i,c in enumerate(a) if 0 <= k-i < len(b))
            print("rank 2 center: shift, k, floor([t^k](m_s*m_{s+3})/[t^k]H_2):",
                  s,k,positive_product//p[k],flush=True)
    print("full ordinary interpolation: (u,v,s), ranks 2 through R, half-coefficients, zeros, drops:",
          (u,v,s), R,total,zeros,drops,flush=True)

for n in range(6):
    for t in (-2,0,1,2,7):
        assert moment_at(n,t) == prod(h+(n+1-h)*t for h in range(1,n+1))

for s,R in [(65,10),(129,8),(257,6)]:
    scan(s,R)
```
