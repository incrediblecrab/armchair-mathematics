```python
from math import comb, factorial, gcd, isqrt, prod
from functools import cache
from collections import Counter

F = [factorial(i) for i in range(1569)]
S = 10**30
B = 320

def exact_div(a, b):
    q, r = divmod(a, b)
    assert r == 0
    return q

def partitions(u, cap):
    if not u:
        yield ()
    else:
        for x in range(min(u, cap), 0, -1):
            for rest in partitions(u-x, x):
                yield (x,) + rest

@cache
def tails(u):
    out = []
    for mu in partitions(u, u):
        z = tuple(x + len(mu)-1-j for j, x in enumerate(mu))
        vand = prod(x-y for j, x in enumerate(z) for y in z[j+1:])
        dim = exact_div(F[u]*vand, prod(F[x] for x in z))
        out.append((z, dim))
    return out

def correction(n, i):
    b = i+1
    m = n-2*b
    assert n < 3*(i+2) and m < b
    total = count = 0
    for u in range(m+1):
        a = n-b-u
        factors = {}
        for z, dim in tails(u):
            l = len(z)
            h, k = a+l+1, b+l
            if l not in factors:
                num, den = F[n]*(h-k), F[h]*F[k]*F[u]
                g = gcd(num, den)
                factors[l] = (num//g, den//g)
            num, den = factors[l]
            # Shifted-row hook formula for (a,b,mu).
            f = exact_div(num*dim*prod((h-v)*(k-v) for v in z), den)
            total += f*f
            count += 1
    return total, count

def occupation(n, i):
    term = comb(n, i)**2 * F[n-i]
    ans = term
    for s in range(i, n):
        term = -exact_div(term*(2*s+1)*(2*s)*(n-s),
                          (s-i+1)*(s+i)*(s+1)**2)
        ans += term
    return ans

# (lo,hi,e) encloses the exact integer in [lo*2^e,hi*2^e].
# Apply L itself, rounding only outwards, not a floating-point ratio map.
def upshift(x, d):
    return -((-x) >> d)

def step(left, mid, right, compress):
    a, b, e = mid
    c, d, f = left
    g, h, v = right
    E = max(2*e, f+v)
    s, t = E-2*e, E-f-v
    lo = ((a*a) >> s) - upshift(d*h, t)
    hi = upshift(b*b, s) - ((c*g) >> t)
    if lo <= 0:
        raise ArithmeticError(("nonpositive or unresolved L entry", lo, hi, E))
    r = max(0, hi.bit_length()-B) if compress else 0
    return (lo >> r, upshift(hi, r), E+r)

def scaled(num, den, e):
    if e >= 0:
        return ((num*S) << e)//den
    return (num*S)//(den << (-e))

def ratio_floors(left, mid, right):
    a, b, e = mid
    c, d, f = left
    g, h, v = right
    shift = f+v-2*e
    return scaled(c*g, b*b, shift), scaled(d*h, a*a, shift)

def run(n):
    K = (n-2)//2
    T = (n-1).bit_length()+1
    low, high = K-1, 2*n-isqrt(2*n*n)+4
    start, end = low-T-1, high+T+1
    row = []
    corrected = shapes = 0
    for i in range(start, end+1):
        c, count = correction(n, i)
        if i == K+1:
            assert c == count == 0
        if n%2 == 0 and i == K:
            assert count == 1 and c == (comb(n,n//2)//(n//2+1))**2
        if n%2 == 1 and i == K:
            assert count == 2
        p = occupation(n, i)-c
        assert p > 0
        row.append((p,p,0))
        corrected += bool(c)
        shapes += count
    print("n,band,input,T,corrected input sites,subtracted shapes:",
          n, (low,high), (start,end), T, corrected, shapes, flush=True)
    first, tracked = {}, {}
    for j in range(T+1):
        bounds = {}
        for i in range(low, high+1):
            t = i-start
            lb, ub = ratio_floors(*row[t-1:t+2])
            assert 0 < lb <= ub < S, (n,j,i,lb,ub)
            bounds[i] = lb, ub
            if 8*(ub+1) <= 3*S:
                first.setdefault(i, j)
            else:
                assert 8*lb > 3*S, ("threshold unresolved",n,j,i)
        winner = max(bounds, key=lambda i: bounds[i][0])
        lb, ub = bounds[winner]
        assert all(v[1] < lb for i,v in bounds.items() if i != winner)
        assert lb//10**15 == ub//10**15
        kl, ku = bounds[K]
        assert kl//10**15 == ku//10**15
        tracked[j] = kl//10**15
        print("depth,argmax,floor(1e15 max q),floor(1e15 q_K):",
              j, winner, lb//10**15, tracked[j], flush=True)
        if j != T:
            nxt = []
            for t in range(1,len(row)-1):
                try:
                    nxt.append(step(*row[t-1:t+2], compress=(j >= 1)))
                except ArithmeticError as err:
                    print("inspect n,k,depth:", n,start+t,j+1, flush=True)
                    raise err
            start += 1
            row = nxt
    print("first crossings (depth,count), K crossing, unexcluded:",
          sorted(Counter(first.values()).items()), first.get(K),
          high-low+1-len(first), flush=True)

for n in (1281,1282,1568):
    run(n)
```
