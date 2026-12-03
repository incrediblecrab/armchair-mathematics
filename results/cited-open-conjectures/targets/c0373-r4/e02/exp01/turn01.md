```python
from math import comb, factorial
from importlib.util import find_spec
from collections import Counter
from time import monotonic
import sys
sys.set_int_max_str_digits(0)
try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

N = 512
S = 1 << 144
start = monotonic()
print("backend", Z.__name__, "flint", bool(find_spec("flint")), flush=True)

def exact_fallback(a):
    j = 0
    while True:
        t = [0] + a + [0]
        b = [v*v - t[k-1]*t[k+1] for k, v in enumerate(a, 1)]
        for k, v in enumerate(b, 1):
            if v < 0:
                print("NEGATIVE n,k,order", len(a), k, j+1,
                      "triple", *t[k-1:k+2], "difference", v, flush=True)
                raise SystemExit
        if all(v*v >= 3*t[k-1]*t[k+1] for k,v in enumerate(a,1)):
            return j
        a, j = b, j+1

def certify(a, trace):
    n = len(a)
    lo, hi = [0]*n, [0]*n
    for i in range(1,n-1):
        q, r = divmod(S*a[i-1]*a[i+1], a[i]**2)
        lo[i], hi[i] = int(q), int(q) + bool(r)
    j, path = 0, []
    while True:
        m = max(hi)
        if trace:
            i = hi.index(m)
            path.append((i+1, (10**9*max(lo))//S, (10**9*m+S-1)//S))
        if 3*m <= S:
            return j, path
        if m >= S:
            return exact_fallback(a), path + ["exact fallback"]
        l, h = [0]*n, [0]*n
        for i in range(1,n-1):
            x, y = lo[i], hi[i]
            l[i] = x*x*(S-hi[i-1])*(S-hi[i+1]) // (S*(S-x)**2)
            d = S*(S-y)**2
            h[i] = (y*y*(S-lo[i-1])*(S-lo[i+1])+d-1)//d
        lo, hi, j = l, h, j+1

# H_k(z)=exp(-z) sum_i u_k(i) z^i/(i!)^2; h[k][i]=(i!)^2 [z^i]H_k.
# H_{k-1}H_{k+1}-H_k^2=H_k(z H_k')'-z(H_k')^2.
h = [[0]*(N+1) for _ in range(N+2)]
for row in h:
    row[0] = 1
fac = Z(1)
hist = Counter()
runs = []
for m in range(1,N+1):
    n = m-1
    fac *= m
    h[0][m] = (-1 if m % 2 else 1)*fac
    b = [Z(comb(n,i)) for i in range(n+1)]
    c = [x*x for x in b]
    d = [(b[i]-b[i-1])**2 for i in range(1,n//2+1)]
    e = [c[i]*(1 if 2*i==n else 2) for i in range(n//2+1)]
    for k in range(1,m):
        A,B,C = h[k-1:k+2]
        v = A[n] + C[n] - 2*B[n]
        if 2*k+2 <= n:
            v += sum(c[i]*A[i]*C[n-i] for i in range(k,n-k-1))
            v -= sum(e[i]*B[i]*B[n-i] for i in range(k+1,n//2+1))
        if 2*k+2 <= n:
            v -= sum(d[i-1]*B[i]*B[m-i] for i in range(k+1,n//2+1))
        B[m] = v

    # Undo the exp(-z) factor, then difference successive cumulative counts.
    w = [Z(1)]*(m+1)
    for i in range(m,0,-1):
        w[i-1] = w[i]*(i*i)//(m-i+1)
    a, prev = [], Z(0)
    for k in range(1,m+1):
        row = h[k]
        f = fac + sum(w[i]*row[i] for i in range(k+1,m+1))
        a.append(f-prev)
        prev = f
    assert min(a)>0 and sum(a)==fac and a[0]==a[-1]==1
    if m>=2:
        assert a[1]+1 == comb(2*m,m)//(m+1)
        assert a[-2]==(m-1)**2
    trace = m in (64,96,128,160,192,256,384,512)
    j,path = certify(a,trace)
    hist[j] += 1
    if not runs or runs[-1][2] != j:
        runs.append([m,m,j])
    else:
        runs[-1][1] = m
    if trace:
        print("n",m,"retire",j,"(k, lower, upper) for 10^9 max u:",path,flush=True)
    if m%64==0:
        print("through",m,"retirement ranges",runs,"seconds",round(monotonic()-start,2),flush=True)
print("certified",N,"histogram",sorted(hist.items()),flush=True)
```
