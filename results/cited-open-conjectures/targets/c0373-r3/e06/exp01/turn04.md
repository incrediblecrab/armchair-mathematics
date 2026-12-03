```python
from math import comb, factorial
from time import monotonic

try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

def upper(n, k):
    m = n-k
    assert 0 <= m <= k
    t = Z(comb(n,k))**2 * factorial(m)
    v = t
    for h in range(m):
        p = (2*k+2*h)*(2*k+2*h+1)*(m-h)
        q = (h+1)*(2*k+h)*(k+h+1)**2
        t, r = divmod(t*p, q)
        assert not r
        v += t if h % 2 else -t
    return v

def whole_row(n):
    # Test whether the observed shoulder minimum is also the whole-row
    # minimum. Use Gessel below the shoulder formula's validity range.
    K = (n+1)//2 + 2
    N = n+K-1
    C, F = [], []
    row = [Z(1)]
    for t in range(N+1):
        C.append([x*x for x in row])
        F.append([(row[i]-row[i-1])**2 for i in range(1,(t+2)//2)])
        row = [Z(1)] + [a+b for a,b in zip(row,row[1:])] + [Z(1)]

    # v[k,i]=(i!)^2 [x^i] E_k, E_k=exp(-x)D_k.
    # Gessel's Toda recurrence becomes
    # E_{k+1}E_{k-1}=E_k^2+E_k(xE'_k)'-x(E'_k)^2.
    # E_k=1+O(x^{k+1}), so all three convolutions have short support.
    prev = [Z(1)]
    for i in range(1,N+1):
        prev.append(-i*prev[-1])
    v = [Z(1), Z(0)]
    for i in range(2,N+1):
        v.append(-(2*i-2)*v[-1]-(i-1)**2*v[-2])

    wgt = [C[n][i]*factorial(n-i) for i in range(n+1)]
    def cumulative(v):
        return sum(x*y for x,y in zip(wgt,v))

    a = [Z(0), cumulative(v)]
    assert a[1] == 1
    old_u = a[1]
    for k in range(1,K):
        w = [Z(1)] + [Z(0)]*(k+1)
        for t in range(k+2,len(v)-1):
            c, f = C[t], F[t]
            z = 2*v[t] + v[t+1] - prev[t]
            # Symmetrized coefficient of E_k^2, excluding its two ends.
            z += 2*sum(c[i]*v[i]*v[t-i] for i in range(k+1,(t+1)//2))
            if t % 2 == 0 and t//2 >= k+1:
                z += c[t//2]*v[t//2]**2
            # At i+j=t+1, the differentiated pair contributes
            # (binom(t,i)-binom(t,i-1))^2 v[i]v[j] for i<j.
            z += sum(f[i-1]*v[i]*v[t+1-i] for i in range(k+1,(t+2)//2))
            z -= sum(c[i]*prev[i]*w[t-i] for i in range(k,t-k-1))
            w.append(z)
        prev, v = v, w
        u = cumulative(v)
        a.append(u-old_u)
        old_u = u

    for k in range((n+1)//2,K+1):
        assert a[k] == upper(n,k)
    a += [upper(n,k) for k in range(K+1,n+1)]
    assert a[1] == a[n] == 1 and sum(a) == factorial(n)
    return a[1:]

def certify(n):
    start = monotonic()
    a = whole_row(n)
    print("reconstructed full row", n, "seconds", round(monotonic()-start,2), flush=True)
    for j in range(10):
        neg = next((i+1 for i,x in enumerate(a) if x < 0),None)
        if neg is not None:
            print("COUNTEREXAMPLE", n, neg, j, flush=True)
            return
        assert min(a) > 0
        below = []
        best = None
        for i in range(1,n-1):
            A, B = a[i]**2, a[i-1]*a[i+1]
            q = 10**12*A//B
            if best is None or q < best or (q == best and A*b0 < a0*B):
                best, arg, a0, b0 = q, i+1, A, B
            if q < 2618033988749 or (q == 2618033988749 and
                    (2*A < 3*B or (2*A-3*B)**2 < 5*B**2)):
                below.append(i+1)
        print("n", n, "depth", j, "whole_row_argmin", arg,
              "floor(1e12*min_rho)", int(best), "below_R", len(below),
              "span", (below[0],below[-1]) if below else None, flush=True)
        if not below:
            return
        a = [a[0]**2] + [y*y-x*z for x,y,z in zip(a,a[1:],a[2:])] + [a[-1]**2]
    raise ArithmeticError("no stopping certificate by depth 9")

assert whole_row(10) == [1,16795,569794,1100902,296326,38281,2521,81,1] or \
       whole_row(10) == [1,16795,569794,1604098,1100902,296326,38281,2521,81,1]
certify(401)
```
