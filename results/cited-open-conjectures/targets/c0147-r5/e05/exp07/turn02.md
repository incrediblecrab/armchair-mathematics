```python
from functools import cache
from itertools import product
from collections import Counter
from math import comb
from time import monotonic

def test(k):
    start = monotonic()
    mu = (2*k+1, k+2, k-1, 2)
    nu = tuple(sum(r >= j for r in mu) for j in range(1, mu[0]+1))
    n = sum(mu)
    @cache
    def cells(shape):
        return tuple((i,j,r-j,sum(s >= j for s in shape[i+1:]))
                     for i,r in enumerate(shape) for j in range(1,r+1))
    D = sum(a+k*(l+1)-1 for i,j,a,l in cells(mu))
    L = D//2

    # Each numerator is a signed sum of at most (6k)^n monomials by (2.5).
    # Thus balanced base-B decoding through degree L is exact even if some
    # desired coefficients are negative. No positivity assumption is used.
    bound = (6*k)**n * comb(L+n,n)
    w = (2*bound).bit_length()
    B = 1 << w
    M = (1 << (w*(L+1))) - 1
    def weight(value, shift, factors):
        if shift > L or not value:
            return 0
        value = (value << (w*shift)) & M
        for e,h in factors:
            if e > L or not h:
                continue
            assert e > 0
            s = e*w
            if h > 0:
                for _ in range(h):
                    value = (value - (value << s)) & M
            else:
                for _ in range(-h):
                    step = s
                    while step < w*(L+1):
                        value = (value + (value << step)) & M
                        step *= 2
        return value

    @cache
    def principal(shape):
        f = Counter()
        for i,j,a,l in cells(shape):
            f[k*j-i] += 1
            f[k*a+l+1] -= 1
        return weight(1, sum(i for i,j,a,l in cells(shape)), f.items())

    @cache
    def strips(big):
        return tuple((tuple(x for x in s if x), sum(big)-sum(s))
                     for s in product(*(range(b,a+1)
                         for a,b in zip(big,big[1:]+(0,)))))

    @cache
    def psi(big, small):
        old = small + (0,)*(len(big)-len(small))
        changed = {j for a,b in zip(old,big) for j in range(a+1,b+1)}
        f = Counter()
        for i,j,a,l in cells(big):
            if old[i] == big[i] or j > old[i] or j in changed:
                continue
            a0 = old[i]-j
            f[k*a0+l+1] += 1
            f[k*(a0+1)+l] -= 1
            f[k*a+l+1] -= 1
            f[k*(a+1)+l] += 1
        return tuple((e,h) for e,h in f.items() if h)

    @cache
    def extract(shape,m,u,v):
        # The k-letter and 2k-letter prefix shapes must fit in these rows.
        if (len(shape) > m or sum(shape[k:]) > u+v
                or sum(shape[2*k:]) > v or sum(shape) < u+v):
            return 0
        if m == k:
            return principal(shape) if u == v == 0 else 0
        vblock = m > 2*k
        pos = (m-1) % k
        need = v if vblock else u
        out = 0
        for small,h in strips(shape):
            if h > need or (pos == 0 and h != need) or len(small) >= m:
                continue
            child = extract(small,m-1,u if vblock else u-h,v-h if vblock else v)
            if child:
                out += weight(child, pos*h, psi(shape,small))
        return out & M

    norm = Counter(k*a+l+1 for i,j,a,l in cells(nu))
    norm[1] -= n
    targets = [(k+2,3,1),(k+1,3,-1),(k+1,2,1),
               (k+3,2,-1),(k+3,1,1),(k+2,1,-1)]
    F = [0]*(D+1)
    terms = []
    for u,v,sgn in targets:
        z = weight(extract(nu,3*k,u,v),0,norm.items())
        half = []
        for d in range(L+1):
            c = z & (B-1)
            if 2*c >= B:
                c -= B
            assert abs(c) <= bound
            half.append(sgn*c)
            z = (z-c) >> w
        # The q-inverted alphabet is q^(1-k) times the original alphabet
        # separately in each block. Monic P is fixed by parameter inversion.
        a = [half[min(d,D-d)] for d in range(D+1)]
        terms.append((sum(a),a[L]))
        F = [b+c for b,c in zip(F,a)]
    pos = [i for i,c in enumerate(F) if c > 0]
    neg = [(i,c) for i,c in enumerate(F) if c < 0]
    if k == 3:
        assert (len(pos), sum(F), F[L]) == (95,5056566829056,209903680538)
    print("k, D:",k,D," signed (value at 1, central coefficient):",terms)
    print("positive span/count, zeros, negatives:",
          (pos[0],pos[-1],len(pos)) if pos else None,F.count(0),neg[:20])
    print("first four occupied coefficients:",[(i,F[i]) for i in pos[:4]])
    print("F(1), [q^floor(D/2)]F, unimodal:",
          sum(F),F[L],all(F[i]<=F[i+1] for i in range(L)))
    print("seconds:",round(monotonic()-start,2),flush=True)
    for f in (extract,psi,strips,principal,cells):
        f.cache_clear()
    return bool(neg)

for k in (3,4,5,6):
    if test(k):
        break
```
