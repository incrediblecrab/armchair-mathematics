```python
from math import comb, factorial
from time import monotonic
import signal
from sympy import Poly, Rational, ZZ, symbols

# Put u = 1/q and P_n = q^(-binom(n,2)) h_n. Theorem 4.1 gives
# P_n = 1 + sum_{d>=2} [n:d]_u P_{n-d}(x+...+x^(d-1)).
# Certify whole u-intervals using sign witnesses, without a discriminant.
t = symbols("t")
N = 36
width = factorial(N).bit_length() + 1
mask = (1 << width) - 1

def polynomials():
    row, H = [1], [[1]]
    for n in range(1, N+1):
        row = [1] + [row[d-1] + (row[d] << (width*d)) for d in range(1,n)] + [1]
        m = (n-1)//2
        diff = [0]*(m+1)
        for d in range(2,n+1):
            for j,c in enumerate(H[n-d][:m]):
                v = row[d]*c
                diff[j+1] += v
                if j+d <= m:
                    diff[j+d] -= v
        low, s = [1], 0
        for i in range(1,m+1):
            s += diff[i]
            low.append(s)
        H.append(low + (low[::-1] if n%2 == 0 else low[-2::-1]))
        if n < 17:
            continue
        L = comb(n,2)
        raw, total = [], 0
        for k, packed in enumerate(low):
            # No carries: P_n has nonnegative coefficients summing to n! at (u,x)=(1,1).
            a = []
            for _ in range(L+1):
                a.append(packed & mask)
                packed >>= width
            assert not packed
            total += sum(a)*(1 if 2*k == n-1 else 2)
            for j,b in enumerate(raw):
                w = comb(n-1-2*j,k-j)
                a = [c-w*z for c,z in zip(a,b)]
            raw.append(a)
        assert total == factorial(n)
        F = []
        for k,a in enumerate(raw):
            assert not any(a[:k]) and a[k] == comb(n-1-k,k) and min(a) >= 0
            b = a[k:]
            while b[-1] == 0:
                b.pop()
            F.append(b)
        yield n,F  # F(u,t) = gamma(P_n; t/u), extended polynomially to u=0.

def positive_on(c, a, b, order=6):
    # Prove c((a+z)/2^b)>0 for 0<=z<=1. Keep dyadic lower bounds
    # for the first Taylor coefficients and for the remaining polynomial.
    p, tail = [0]*order, 0
    for v in reversed(c):
        tail = ((a + (tail < 0))*tail + p[-1]) >> b
        for j in range(order-1,0,-1):
            p[j] = (a*p[j] + p[j-1]) >> b
        p[0] = ((a*p[0]) >> b) + (v << 96)
    for v in reversed(p):
        tail = v + min(0,tail)
    return tail > 0

def uniform(n,F):
    m, L = len(F)-1, max(map(len,F))-1
    cols = list(zip(*(p + [0]*(L+1-len(p)) for p in F)))
    pending, leaves, depth = [(0,1)], 0, 0
    while pending:
        a,b = pending.pop()
        assert b <= 20, ("unresolved parameter interval",n,a,b)
        num, shift = 2*a+1,b+1
        pw = [(num**i) << (shift*(L-i)) for i in range(L+1)]
        g = [sum(v*w for v,w in zip(p,pw)) for p in F]
        f = Poly.from_list(g[::-1],t,domain=ZZ).primitive()[1]
        boxes = f.intervals(eps=Rational(1,10**5))
        if len(boxes) != m or any(k != 1 for _,k in boxes):
            print("Unresolved midpoint: r =",n,"u =",Rational(num,2**shift),
                  "square-free factors =",[(p.degree(),k) for p,k in f.sqf_list()[1]],
                  "isolators =",boxes,flush=True)
            return False
        for i in range(1,m):
            # Separators lie between consecutive roots, ordered from left to right.
            s = (boxes[i-1][0][1] + boxes[i][0][0])/2
            s = Rational(s).limit_denominator(10**6)
            A,B = int(s.p),int(s.q)
            sign = (-1)**(m-i)
            w = [sign*A**k*B**(m-k) for k in range(m+1)]
            c = [sum(v*y for v,y in zip(col,w)) for col in cols]
            if s >= 0 or not positive_on(c,a,b):
                pending.extend([(2*a+1,b+1),(2*a,b+1)])
                break
        else:
            # F(0 in t)>0 and its leading coefficient is positive throughout.
            # The m-1 certified separator signs therefore force m distinct negative roots.
            leaves += 1
            depth = max(depth,b)
    print("r =",n,"all real q >= 2 certified; negative gamma roots =",m,
          "dyadic panels =",leaves,"max denominator = 2^"+str(depth),
          "elapsed =",round(monotonic()-start,1),flush=True)
    return True

def timeout(*_):
    raise TimeoutError

signal.signal(signal.SIGALRM,timeout)
signal.alarm(265)
start = monotonic()
try:
    for n,F in polynomials():
        if not uniform(n,F):
            break
except TimeoutError:
    print("Time limit; only the fully certified ranks printed above count.",flush=True)
finally:
    signal.alarm(0)
```
