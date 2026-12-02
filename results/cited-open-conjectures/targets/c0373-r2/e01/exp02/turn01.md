```python
from math import comb, factorial
from collections import Counter

N = 256
fac = [factorial(i) for i in range(N + 1)]

# U[k][m] = (m!)^2 [s^m] F_k(s), where F_k is Gessel's determinant.
# Desnanot-Jacobi on the Bessel Toeplitz matrix gives
# F_{k-1} F_{k+1} = F_k (s F_k'' + F_k') - s (F_k')^2.
# At degree m this determines U[k][m+1] from previously computed sizes.
U = [fac.copy() for _ in range(N + 1)]
U[0] = [1] + [0] * N
for m in range(1, N):
    c = [comb(m, i) for i in range(m + 1)]
    b = [v*v for v in c]
    e = [0] + [c[i]*(c[i] - c[i-1]) for i in range(1, m + 1)]
    for k in range(1, m + 1):
        left, mid, right = U[k-1:k+2]
        U[k][m+1] = (
            sum(b[i]*left[i]*right[m-i] for i in range(m + 1))
            - sum(e[i]*mid[i]*mid[m+1-i] for i in range(1, m + 1))
        )

def row(n):
    return [0] + [U[k][n]-U[k-1][n] for k in range(1, n+1)]

assert row(8)[1:] == [1, 1429, 14337, 17557, 6105, 841, 49, 1]
for n in range(2, N+1):
    assert U[1][n] == 1 and U[2][n] == comb(2*n, n)//(n+1)
    assert row(n)[-2:] == [(n-1)**2, 1]
print("Exact Gessel table ready.", flush=True)

BITS = 256
S = 1 << BITS
T = 16
worst = [(-1, None, None, None) for _ in range(T)]
threshold = Counter()
centers = screened = repairs = 0

def ceildiv(x, y):
    return -(-x//y)

def direct(p, k, depth):
    a = p[k-depth:k+depth+1]
    for _ in range(depth-1):
        a = [y*y-x*z for x,y,z in zip(a,a[1:],a[2:])]
    x,y,z = a
    return y*y-x*z, x*z, y*y

def certificate(p, n, k, depth, value, target):
    mag = abs(value)
    print("DIRECT", "n,k,depth =", (n,k,depth), "target =", target,
          "sign =", (value > 0)-(value < 0), "magnitude bits =", mag.bit_length(),
          "top 64 magnitude bits =", mag >> max(0,mag.bit_length()-64))
    print("Exact P stencil in increasing k:", p[k-depth:k+depth+1], flush=True)

for n in range(64, N+1):
    p = row(n)
    assert min(p[1:]) > 0 and sum(p) == fac[n]
    # Both sides of the squared comparisons are nonnegative for 1 <= k <= n.
    target = [k for k in range(1,n+1)
              if (31*n-16*k)**2 <= 512*n*n <= (33*n-16*k)**2]
    lo, hi = target[0], target[-1]
    centers += len(target)
    # Independent one-point coefficient check, one shoulder site per size.
    j = (lo+hi)//2
    assert n < 2*(j+1)
    assert p[j] == sum((-1)**(m-j)*comb(n,m)**2*fac[n-m]*comb(2*m-1,m-j)
                       for m in range(j,n+1))
    start, stop = lo-T+1, hi+T-1
    assert 1 <= start-1 and stop+1 <= n
    bounds = []
    for k in range(start,stop+1):
        num, den = S*p[k-1]*p[k+1], p[k]**2
        bounds.append((num//den,ceildiv(num,den)))
    first_small = None
    for d in range(T):
        for i,(l,h) in enumerate(bounds):
            if h >= S:
                k = start+i
                value, num, den = direct(p,k,d+1)
                repairs += 1
                if value <= 0:
                    certificate(p,n,k,d+1,value,lo <= k <= hi)
                    raise SystemExit
                assert den > 0
                bounds[i] = (S*num//den,ceildiv(S*num,den))
                if bounds[i][1] >= S:
                    print("Strictly positive but requires finer grid:", n,k,d+1)
                    raise SystemExit
        window = bounds[lo-start:hi-start+1]
        assert len(window) == len(target)
        screened += len(window)
        h, k, l = max((h,k,l) for k,(l,h) in zip(target,window))
        if h > worst[d][0]:
            worst[d] = (h,n,k,l)
        if first_small is None and 3*h <= S:
            first_small = d
        if d == 0 and n in (64,128,192,256):
            print("initial shoulder maximum: (n,window,k,q bounds in millionths)",
                  n,(lo,hi),k,(10**6*l//S,ceildiv(10**6*h,S)))
        if d+1 < T:
            nxt = []
            for (ll,lh),(cl,ch),(rl,rh) in zip(bounds,bounds[1:],bounds[2:]):
                low = cl*cl*(S-lh)*(S-rh) // (S*(S-cl)**2)
                high = ceildiv(ch*ch*(S-ll)*(S-rl), S*(S-ch)**2)
                nxt.append((low,high))
            bounds = nxt
            start += 1
    threshold[first_small] += 1

print("Sizes, target (n,k) pairs, positive target iterates, exact repairs:",
      N-63,centers,screened,repairs)
print("First ratio depth with whole target window q <= 1/3:",dict(threshold))
print("d, witness n,k, lower/upper millionths for global target max q, upper power of two")
for d,(h,n,k,l) in enumerate(worst):
    print(d,n,k,10**6*l//S,ceildiv(10**6*h,S),(h-1).bit_length()-BITS)
```
