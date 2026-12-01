```python
from functools import lru_cache

@lru_cache(None)
def gaussian(n, k, q):
    if k < 0 or k > n:
        return 0
    k = min(k, n-k)
    a = b = 1
    for i in range(k):
        a *= q**(n-i) - 1
        b *= q**(k-i) - 1
    return a // b

def projective_alpha(q, N):
    @lru_cache(None)
    def ambient(d, n, mask):
        if not mask:
            return 1
        s = mask.bit_length()
        rest = mask ^ (1 << (s-1))
        return sum(
            gaussian(d, a, q) * math.comb(n, s-a) * ambient(a, s-a, rest)
            for a in range(min(d, s)+1)
            if 0 <= s-a <= n
        )
    blocks = q**6 * math.comb(N, 4)
    alpha = {}
    for mask in range(64):
        if mask & 32:
            t = mask ^ 32
            alpha[mask] = (ambient(6, N, mask)
                           + blocks*(ambient(3, 4, t)-ambient(3, 4, mask)))
        else:
            alpha[mask] = ambient(6, N, mask)
    return alpha

def cubic_discriminant(g):
    a, b, c, d = (list(g) + [0]*4)[:4]
    return b*b*c*c - 4*a*c**3 - 4*b**3*d + 18*a*b*c*d - 27*a*a*d*d

def negative_zeta(alpha, rank, m):
    return sum(
        (-1)**(rank+k+1) *
        sum(v for s, v in alpha.items() if s.bit_count() == k) *
        math.comb(m+k, k+1)
        for k in range(rank)
    )

candidates = []
for q in (2,3,4,5,7,8,11,17,31,47,81,97,149,256,512,1024,10007):
    for N in sorted({4, min(q**3, 13), max(4,q), max(4,q*q), q**3//2, q**3}):
        if not 4 <= N <= q**3:
            continue
        alpha = projective_alpha(q, N)
        g = gamma_from_beta(flag_h(alpha), 7)
        disc = cubic_discriminant(g)
        if disc < 0:
            candidates.append(("C", q, N, g))
            print("EXACT NEGATIVE DISCRIMINANT", candidates[-1], disc)
        w = [negative_zeta(alpha,7,m) for m in range(1,13)]
        for j in range(1,len(w)-1):
            if w[j]**2 < w[j-1]*w[j+1]:
                print("NEGATIVE-ZETA WITNESS C",q,N,j+1,w[j-1:j+2])
                candidates.append(("W-C",q,N,j+1))
for q in (3,7,17,47,97,512,10007):
    for m in sorted({0,1,(q*q+1)//2,q*q+q+1}):
        alpha = affine_flags(q,m)
        w = [negative_zeta(alpha,4,j) for j in range(1,31)]
        for j in range(1,len(w)-1):
            if w[j]**2 < w[j-1]*w[j+1]:
                print("NEGATIVE-ZETA WITNESS AFFINE",q,m,j+1,w[j-1:j+2])
                candidates.append(("W-A",q,m,j+1))
print("Candidates:",len(candidates))
print("Sample C(2,8) dual gamma:",gamma_from_beta(flag_h(projective_alpha(2,8)),7))
```

