```python
from math import factorial
from time import monotonic

try:
    from gmpy2 import mpz as Z
except ImportError:
    try:
        from flint import fmpz as Z
    except ImportError:
        Z = int

def muladd(out, a, b, sign):
    for j, v in enumerate(b):
        if not v:
            continue
        if sign < 0:
            v = -v
        for k in range(min(len(a), 7-j)):
            if a[k]:
                out[j+k] += a[k] * v

def digits(value, w, degree):
    value = int(value)
    radix = 1 << w
    mask = radix - 1
    out = []
    for _ in range(degree + 1):
        c = value & mask
        if c >= radix // 2:
            c -= radix
        out.append(c)
        value = (value - c) >> w
    assert value == 0
    return out

def group(r, N):
    I = tuple(m + N*(m >= 2) for m in range(r))
    Es = sorted({N, N+1, 2*N})
    full = (1 << r) - 1
    Jmax = tuple(range(r-1)) + (r-1+max(Es),)

    # Bound every signed coefficient by the permanent at z=t=1.
    perm = [1] + [0]*full
    for mask in range(1, full+1):
        j = Jmax[mask.bit_count()-1]
        for i in range(r):
            if mask & (1 << i):
                n = I[i] + j
                perm[mask] += perm[mask ^ (1 << i)] * (1+n)**max(0,n-1)
    w = perm[full].bit_length() + 1
    memo = {}

    def B(n):
        if n not in memo:
            assert n > 0
            f = [Z(1)]
            for h in range(1, n):
                f = [((c*h) << w) + c*(n-h) + (f[k-1] if k else 0)
                     for k, c in enumerate(f)] + ([f[-1]] if len(f)<7 else [])
            memo[n] = f
        return memo[n]

    def col(j):
        return [[0] + B(j)[:6]] + [B(i+j) for i in I[1:]]

    # Laplace expansion down the last column of each row-subset minor.
    dp = {0: [Z(1)]}
    def expand(mask, column):
        out = [0]*7
        bits, sign = mask, 1
        while bits:
            i = bits.bit_length()-1
            bit = 1 << i
            muladd(out, dp[mask ^ bit], column[i], sign)
            bits ^= bit
            sign = -sign
        return out

    cols = [None] + [col(j) for j in range(1,r-1)]
    for mask in range(1, full+1):
        k = mask.bit_count()
        if k <= r-2:
            dp[mask] = expand(mask, cols[k])

    for E in Es:
        J = tuple(range(r-1)) + (r-1+E,)
        S = sum(I)+sum(J)
        last = col(J[-1])
        main = expand(full ^ 1, last)       # det M
        net = main.copy()
        for i in range(1,r):
            cofactor = expand(full ^ (1 << i), last)
            muladd(net, cofactor, B(I[i]), (-1)**i)
        for ell in range(1,7):
            d = S-r+1-ell
            a = digits(main[ell], w, d)
            c = digits(net[ell], w, d)
            assert a == a[::-1] and c == c[::-1]
            yield I, J, E, ell, d, a[:d//2+1], c[:d//2+1]

def run():
    start = monotonic()
    smallest = closest = None
    print("integer backend:", Z.__module__, flush=True)
    for r in range(4,10):
        for N in (1,2,4,8,16):
            positive = zero = decreases = ties = nonpositive_main = layers = 0
            for I,J,E,ell,d,main,net in group(r,N):
                layers += 1
                for p,(a,c) in enumerate(zip(main,net)):
                    key = (r,N,E,ell,p)
                    if c < 0:
                        print("NEGATIVE: I,J,(x,a,b) exponents,coefficient:",
                              I,J,(r-1+ell,p,d-p),c,flush=True)
                        return
                    positive += c > 0
                    zero += c == 0
                    nonpositive_main += a <= 0
                    if p:
                        decreases += c < net[p-1]
                        ties += c == net[p-1]
                    if smallest is None or c < smallest[0]:
                        smallest = (c,key,I,J,(r-1+ell,p,d-p))
                    if a > 0 and (closest is None or c*closest[1] < a*closest[0]):
                        closest = (c,a,key,I,J,(r-1+ell,p,d-p))
            print("r,N,layers,positive,zero,decreases,ties,nonpositive_main:",
                  r,N,layers,positive,zero,decreases,ties,nonpositive_main,
                  "elapsed",round(monotonic()-start,1),flush=True)
    print("minimum (coefficient,key,I,J,exponents):",smallest)
    print("smallest net/main (net,main,key,I,J,exponents):",closest)

run()
```
