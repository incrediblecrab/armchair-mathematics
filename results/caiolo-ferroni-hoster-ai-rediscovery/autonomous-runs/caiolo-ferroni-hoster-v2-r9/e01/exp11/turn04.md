```python
from math import comb
from time import monotonic
import signal
from sympy import Poly, ZZ, symbols, oo

def interrupted(*_):
    raise TimeoutError

def ceildiv(a, b):
    return -((-a) // b)

def certify_sturm(g, bits):
    # Enclose each coefficient of the monic Sturm polynomials by integers / S.
    # Only divide a signed remainder by its leading coefficient if proven positive.
    S = 1 << bits
    m = len(g)-1
    def monic(nums):
        d = nums[-1]
        return [(S*a//d, ceildiv(S*a, d)) for a in nums]
    A = monic(g)
    B = monic([i*g[i] for i in range(1, m+1)])
    if min(A[0][0], B[0][0]) <= 0:
        return False
    while len(B) > 1:
        # Since degrees differ by one, the monic quotient is t + C.
        cl, cu = A[-2][0]-B[-2][1], A[-2][1]-B[-2][0]
        if cl < 0:
            return False
        R = []
        prev = (0,0)
        for i, (bl,bu) in enumerate(B[:-1]):
            lo = prev[0] + (cl*bl >> bits) - A[i][1]
            hi = prev[1] + ceildiv(cu*bu, S) - A[i][0]
            if lo <= 0:
                return False
            R.append((lo,hi))
            prev = (bl,bu)
        dl,du = R[-1]
        A, B = B, [((lo << bits)//du, ceildiv(hi << bits, dl))
                   for lo,hi in R[:-1]] + [(S,S)]
    # Full degrees m,m-1,...,0, all positive leading and constant terms:
    # gcd=1, V(-infinity)=m, V(0)=0.
    return True

def scan(q, limit):
    global current
    H, row = [[1]], [1]
    pw = [q**i for i in range(limit+1)]
    mu = [q**comb(i,2) for i in range(limit+1)]
    C = [[comb(i,j) for j in range(i+1)] for i in range(limit+1)]
    maxbits = 0
    for n in range(1,limit+1):
        current = (q,n)
        row = [1] + [row[d-1]+pw[d]*row[d] for d in range(1,n)] + [1]
        D, m = n-1, (n-1)//2
        # Theorem 4.1 grouped by the penultimate flat:
        # h_n = |mu_n| + sum_{d>=2} [n:d]_q |mu_d| h_{n-d}(x+...+x^{d-1}).
        diff = [0]*(m+1)
        for d in range(2,n+1):
            w = row[d]*mu[d]
            for j,a in enumerate(H[n-d][:m]):
                v = w*a
                diff[j+1] += v
                if j+d <= m:
                    diff[j+d] -= v
        low = [mu[n]]
        s = 0
        for i in range(1,m+1):
            s += diff[i]
            low.append(s)
        p = low + (low[::-1] if D%2 else low[-2::-1])
        assert len(p) == n
        H.append(p)
        if n < 5:
            continue
        if (q,n) == (2,5):
            assert p == [1024,7968,14788,7968,1024]
        g = []
        for k in range(m+1):
            g.append(low[k] - sum(a*C[D-2*j][k-j] for j,a in enumerate(g)))
        assert min(g) > 0
        bits = max(96, 3*n)
        while bits <= 16384 and not certify_sturm(g,bits):
            bits *= 2
        if bits > 16384:
            t = symbols("t")
            f = Poly.from_list(g[::-1],t,domain=ZZ).sqf_part()
            cnt = f.count_roots(-oo,0)
            print("exact fallback: (q,r), square-free degree, negative roots:",
                  current, f.degree(), cnt, flush=True)
            if cnt != f.degree():
                print("COUNTEREXAMPLE h ascending =",p,"gamma ascending =",g,flush=True)
                return False
        maxbits = max(maxbits,bits)
        if n in (48,80,120,160,limit):
            print("q =",q,"all ranks 5 through",n,"passed; last gamma degree =",m,
                  "max dyadic precision =",maxbits,"elapsed =",round(monotonic()-start,1),
                  flush=True)
    return True

signal.signal(signal.SIGALRM,interrupted)
signal.alarm(265)
start = monotonic()
current = None
try:
    for q,limit in [(2,180),(3,120),(4,100),(5,96),(7,80),(8,80),(9,80)]:
        if not scan(q,limit):
            break
except TimeoutError:
    print("time budget during (q,r) =",current,"; previous ranks completed",flush=True)
finally:
    signal.alarm(0)
```
