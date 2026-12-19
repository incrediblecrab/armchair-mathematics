```python
from math import factorial, lcm, log
from sympy import symbols, factor

def moment(n, K):
    p = [1] + [0] * K
    for h in range(1, n + 1):
        for j in range(min(h, K), 0, -1):
            p[j] = h*p[j] + (n + 1 - h)*p[j-1]
        p[0] *= h
    return p

def coeff(p, q, k):
    return sum(p[i]*q[k-i]
               for i in range(max(0, k+1-len(q)), min(k+1, len(p))))

# Check every degree up to the midpoint, including a proposed uniform
# lower bound A >= R*B for A=m_N*m_{N+2}, B=m_{N+1}^2.
mom = [moment(n, n) for n in range(131)]
count = 0
for N in range(129):
    s = N + 2
    c = s//2
    num, den = c*s*s, (c+1)*(s-1)**2
    assert num > den
    for k in range(N+2):
        A = coeff(mom[N], mom[N+2], k)
        B = coeff(mom[N+1], mom[N+1], k)
        if A < B:
            print("COUNTEREXAMPLE: I=(0,1), J=", (N, N+1),
                  "a exponent", 2*N+2-k, "b exponent", k, "coefficient", A-B)
            raise SystemExit
        assert den*A >= num*B, (N, k, den*A-num*B)
        count += 1
print("N=0..128: strictly positive midpoint-or-lower coefficients:", count)

def scaled_powers(n, L, K):
    S = [0]*(K+1)
    for h in range(1, n+1):
        z = (n+1-h)*(L//h)
        v = z
        for j in range(1, K+1):
            S[j] += v
            if j < K:
                v *= z
    return S

def newton(S):
    e = [1]
    for j in range(1, len(S)):
        v = sum((-1)**(h-1)*S[h]*e[j-h] for h in range(1, j+1))
        a, rem = divmod(v, j)
        assert rem == 0
        e.append(a)
    x, y, z, w = S[1:5]
    assert 24*e[4] == x**4 - 6*x*x*y + 3*y*y + 8*x*z - 6*w
    return e

print("N k floor(10^6*(N+1)*[t^k](A-B)/[t^k]B)")
for N in (13, 16, 32, 64, 128, 256, 512):
    K = max(4, int(log(N)**2))
    L = lcm(*range(1, N+3))
    u, v, w = [scaled_powers(n, L, K) for n in (N, N+1, N+2)]
    plus = newton([x+y for x, y in zip(u, w)])
    minus = newton([2*x for x in v])
    p, q, r = [moment(n, K) for n in (N, N+1, N+2)]
    f = factorial(N)*factorial(N+1)
    for k in range(K+1):
        diff = (N+2)*plus[k] - (N+1)*minus[k]
        C, rem = divmod(f*diff, L**k)
        B = coeff(q, q, k)
        assert rem == 0 and C == coeff(p, r, k)-B
        if C < 0:
            print("COUNTEREXAMPLE:", N, k, C)
            raise SystemExit
        if k in (4, K):
            print(N, k, 10**6*(N+1)*C//B)
            if N == 13:
                print("  exact ordinary coefficient:", C)

m = symbols("m", integer=True, positive=True)
for s in (2*m, 2*m+1):
    print("s =", s, "uniform lower bound R minus 1 =",
          factor(m*s**2/((m+1)*(s-1)**2)-1))
```
