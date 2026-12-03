```python
from math import comb, factorial, log
from time import monotonic

# Compare the actual counts with the straightened surrogate on the same
# lower-slope families. In particular, is the slow approach at 1/24 still
# present when the surrogate's excess is negligible relative to P itself?
sizes = (432, 768, 1152)
denoms = (24, 16, 12, 8, 6, 4)
N = max(sizes)
start = monotonic()
fac = [1]
for i in range(1, N+1):
    fac.append(fac[-1]*i)

S = []
for m in range(N+1):
    c = 1
    r = [1]
    for i in range(1, m//2+1):
        c = c*(m+1-i)//i
        r.append(c*c)
    S.append(r)

def exact(x, d):
    q, r = divmod(x, d)
    assert not r
    return q

def weights(n):
    w = [fac[n]]
    for d in range(1, n+1):
        w.append(exact(w[-1]*(n-d+1), d*d))
    return w

def actual_cdf(h, w):
    n = len(w)-1
    if h == 0:
        return int(n == 0)
    if h >= n:
        return fac[n]
    # F= -x G'_h/G_h, G_h=exp(-x)D_h, factorial-scaled as in turn 2.
    f, g = [0]*(n+1), [1]+[0]*n
    f[h+1], g[h+1] = h+1, -1
    ans = w[0]-w[h+1]
    for m in range(h+2, n+1):
        s, v = -(4*m-6)*m*m*f[m-1], 0
        for i in range(h+1, (m+1)//2):
            l = m-i
            z = S[m][i]
            s += (12*i*l-4*m)*z*f[i]*f[l]
            v += z*(f[i]*g[l]+f[l]*g[i])
        i = m//2
        if 2*i == m and i>h:
            z = S[m][i]*f[i]
            s += (6*i*i-2*m)*z*f[i]
            v += z*g[i]
        f[m] = exact(s, m*((m-1)**2-h*h))
        g[m] = exact(-f[m]-v, m)
        ans += w[m]*g[m]
    assert 0 < ans <= w[0]
    return ans

def surrogate(k, w):
    # The poissonized shifted-row occupancy is sum_{r>=k} J_r(2 sqrt(x))^2.
    # Vandermonde followed by the alternating partial binomial sum gives
    # (d!)²[x^d] of this tail as (-1)^(d-k) binom(2d-1,d-k).
    z, ans = 1, w[k]
    for d in range(k, len(w)-1):
        z = exact(-z*(2*d)*(2*d+1), (d+1-k)*(d+k))
        ans += z*w[d+1]
    return ans

# Independently verify BOTH quantities by Young branching and RSK, counting
# each shape once at its first row and once at each positive shifted site.
dims = {(): 1}
for n in range(1, 21):
    nxt = {}
    for shape, dim in dims.items():
        for i, v in enumerate(shape+(0,)):
            if i and shape[i-1] == v:
                continue
            t = shape[:i]+(v+1,)+shape[i+1:]
            nxt[t] = nxt.get(t, 0)+dim
    dims = nxt
    p, occupied = [0]*(n+1), [0]*(n+1)
    for shape, dim in dims.items():
        p[shape[0]] += dim*dim
        for i, v in enumerate(shape):
            if v-i > 0:
                occupied[v-i] += dim*dim
    w = weights(n)
    u = 0
    for k in range(1, n+1):
        u += p[k]
        assert actual_cdf(k, w) == u
        assert surrogate(k, w) == occupied[k]
print("RSK checks passed for all 210 sites through n=20", flush=True)

def log2floor(a, b):
    if not a:
        return "-inf"
    e = a.bit_length()-b.bit_length()
    if (a < b<<e) if e >= 0 else (a<<(-e) < b):
        e -= 1
    return e

print("n k slope floor(log2(excess/H)) floor(log2(excess/P))"
      " floor(1e6*actual_rho0) actual_nK0 surrogate_nK0 predicted", flush=True)
for n in sizes:
    w = weights(n)
    cache = {}
    for b in denoms:
        k = n//b
        assert k*b == n
        for h in range(k-2, k+2):
            if h not in cache:
                cache[h] = actual_cdf(h, w)
        p = [cache[i]-cache[i-1] for i in range(k-1, k+2)]
        s = [surrogate(i, w) for i in range(k-1, k+2)]
        assert all(0 < x <= y for x,y in zip(p,s))
        E = s[1]-p[1]
        # All extra shapes have p>=q>=k+1. The raw upper bound for
        # (p,q)=(k+1,k+1) decreases by a factor at most r/d on each
        # row increment, giving a rigorous geometric bound when r<d.
        r, d = n-2*(k+1), (k+2)**2
        if 0 <= r < d:
            base = exact(fac[n]**2, fac[k+1]**4*fac[r])
            assert E*(d-r)**2 <= base*d*d
        A, B = p[1]**2, p[0]*p[2]
        if A < B:
            print("EXACT NEGATIVE at (n,k,depth)", n, k, 1,
                  "floor(log2(abs))", log2floor(B-A,1),
                  "residue mod 1000000007", (A-B)%1000000007, flush=True)
            raise SystemExit
        print(n,k,f"1/{b}",log2floor(E,w[k]),log2floor(E,p[1]),10**6*A//B,
              f"{n*log(A/B):.6f}",f"{n*log(s[1]**2/(s[0]*s[2])):.6f}",
              f"{2*b+b/(b-1):.6f}",flush=True)
    print("seconds through",n,round(monotonic()-start,1),flush=True)
```
