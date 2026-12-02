```python
from math import comb, factorial, isqrt
from sympy import integer_nthroot

seed = (64, 96, 128, 160, 192, 224, 256)
N, T = max(seed), 12

def window(n):
    S = 1 << 64
    a = isqrt(n * S*S)
    b = a + (a*a != n * S*S)
    c, exact = integer_nthroot(n * S**6, 6)
    e = c + (not exact)
    ceil = lambda x: -((-x)//S)
    lo, hi = ceil(2*a-5*e), (2*b+2*e)//S
    assert lo == ceil(2*b-5*c) and hi == (2*a+2*c)//S
    return max(1, lo), min(n, hi)

ns = list(seed) + [n for n in range(64, N+1) if n not in seed]
W = {n: window(n) for n in ns}
K = max(hi+T for lo, hi in W.values())
M = N+K-1
fac = [factorial(i) for i in range(M+1)]
sq, paired = [], []
for m in range(M+1):
    b = [comb(m,i) for i in range(m+1)]
    sq.append([x*x for x in b])
    paired.append([(b[i]-b[i-1])**2 for i in range(1, m//2+1)])

# U[r][m] = (m!)^2 [s^m]D_r. In the Toda numerator, pairing
# indices i and m+1-i gives the weight (C(m,i)-C(m,i-1))^2.
U = [[1]+[0]*M, [1]*(M+1)]
for r in range(1, K):
    prev, cur = U[-2:]
    nxt = fac[:r+2]
    for m in range(r+2, M-r+1):
        v = cur[m+1] + sum(w*cur[i]*cur[m+1-i]
                            for i,w in enumerate(paired[m], 1))
        v -= sum(sq[m][i]*prev[i]*nxt[m-i] for i in range(1,m+1))
        assert cur[m] <= v <= fac[m]
        nxt.append(v)
    U.append(nxt)

def P(n,k):
    return U[k][n]-U[k-1][n] if 1 <= k <= n else 0

assert all(U[2][n] == comb(2*n,n)//(n+1) for n in range(N+1))
assert [P(8,k) for k in range(1,9)] == [1,1429,14337,17557,6105,841,49,1]
assert all(sum(P(n,k) for k in range(1,n+1)) == fac[n] for n in range(1,K+1))

# Bound q=ac/b^2 by integer endpoints divided by S. For positive
# inputs, the exact next ratio is (q/(1-q))^2 (1-q_left)(1-q_right).
# Thus directed integer division certifies signs without rounding assumptions.
S = 1 << 1024
def up(a,b):
    return -((-a)//b)

def exact_stencil(n,k,d):
    a = [P(n,j) for j in range(k-d,k+d+1)]
    inputs = a[:]
    for _ in range(d):
        a = [b*b-x*y for x,b,y in zip(a,a[1:],a[2:])]
    return inputs, a[0]

sites = [[] for _ in range(T+1)]
for n in ns:
    lo, hi = W[n]
    def band(d):
        return range(max(1,lo-(T-d)), min(n,hi+(T-d))+1)
    Q = {}
    for k in band(1):
        a, b = S*P(n,k-1)*P(n,k+1), P(n,k)**2
        Q[k] = (a//b, up(a,b))
    for d in range(1,T+1):
        for k,(l,h) in Q.items():
            if h >= S:
                inputs, value = exact_stencil(n,k,d)
                print("ratio reached sign threshold:", n,k,d,
                      "in window:", lo <= k <= hi, "inputs:", inputs,
                      "sign:", (value>0)-(value<0), "bits:", value.bit_length())
                if value.bit_length() < 13000:
                    print("exact value:", value)
                else:
                    print("exact value in hex:", hex(value))
                raise SystemExit
            if lo <= k <= hi:
                sites[d].append((l,h,n,k))
        if d == T:
            break
        R = {}
        for k in band(d+1):
            if k in (1,n):
                R[k] = (0,0)
                continue
            l,h = Q[k]
            al,ah = Q[k-1]
            bl,bh = Q[k+1]
            R[k] = (l*l*(S-ah)*(S-bh)//(S*(S-l)**2),
                    up(h*h*(S-al)*(S-bl), S*(S-h)**2))
        Q = R

def summarize(rows):
    l,h,n,k = max(rows, key=lambda x:x[0])
    unique = all(H < l for L,H,N0,K0 in rows if (N0,K0) != (n,k))
    scale = 10**12
    return (n,k,unique, ((S-h)*scale//S, up((S-l)*scale,S)),
            (l.bit_length()-1-1024, h.bit_length()-1-1024))

print("All tested entries strictly positive. Total window sites by depth:",
      [len(rows) for rows in sites[1:]])
print("Columns: n, k, certified unique minimum, margin bounds / 10^12, floor(log2(q)) bounds")
for n in seed:
    print("seed", n, "window", W[n], "depth 1", summarize([s for s in sites[1] if s[2]==n]),
          "depth 5", summarize([s for s in sites[5] if s[2]==n]))
for d in range(1,T+1):
    print("all n, depth", d, summarize(sites[d]))
```
