```python
from collections import Counter
from functools import cache
from itertools import accumulate, permutations, product
from math import comb

def numerator(r):
    mu, lam, delta = (r, 3, 1, 0), (r-2, 3, 2, 1), (3, 2, 1, 0)
    n = sum(mu)
    A = sum(comb(w, 2) for w in mu)
    B = n + sum(i*w for i, w in enumerate(mu))
    K, D = A+1, A+(A+1)*B
    coeff = [0]*(D+1)
    contents = Counter()
    for p in permutations(delta):
        beta = tuple(l+d-v for l, d, v in zip(lam, delta, p))
        if min(beta) >= 0:
            inv = sum(p[i] < p[j] for i in range(4) for j in range(i+1, 4))
            contents[tuple(sorted(beta, reverse=True))] += (-1)**inv

    @cache
    def strips(big, m):
        out = []
        for small in product(*(range(v, w+1) for w,v in zip(big, big[1:]+(0,)))):
            if sum(big)-sum(small) != m:
                continue
            e = Counter()
            for i,w in enumerate(small):
                if w == big[i]:
                    continue
                for c in range(1, w+1):
                    l = sum(v >= c for v in small[i+1:])
                    if l == sum(v >= c for v in big[i+1:]):
                        a, z = w-c, big[i]-c
                        e.update((a+K*(l+1), z+1+K*l))
                        e.subtract((a+1+K*l, z+K*(l+1)))
            out.append((small, e))
        return out

    def visit(big, beta, factors, weight):
        if beta:
            for small, e in strips(big, beta[-1]):
                f = factors.copy()
                f.update(e)
                visit(small, beta[:-1], f, weight)
            return
        assert not any(big)
        u = [weight]+[0]*D
        for e,m in factors.items():
            assert e > 0
            for _ in range(m):
                for i in range(D, e-1, -1):
                    u[i] -= u[i-e]
            for _ in range(-m):
                for i in range(e, D+1):
                    u[i] += u[i-e]
        for i,v in enumerate(u):
            coeff[i] += v

    cells = Counter(w-c+K*(1+sum(v >= c for v in mu[i+1:]))
                    for i,w in enumerate(mu) for c in range(1, w+1))
    for beta,w in contents.items():
        if w:
            visit(mu, beta, cells, w)
    return n, A, B, [(i % K, i // K, v) for i,v in enumerate(coeff) if v]

for r in (5, 6, 7):
    n,A,B,F = numerator(r)
    small_bad, zero_k = [], []
    for k in range(1, A+1):
        u = [0]*(A+B*k+1)
        for a,b,v in F:
            u[a+b*k] += v
        for _ in range(n):
            u = list(accumulate(u))
        assert not any(u[-n:]) and u[:-n] == u[:-n][::-1]
        if not any(u):
            zero_k.append(k)
        small_bad.extend((k,d,v) for d,v in enumerate(u) if v < 0)

    # Divisibility for every k: each order-i Taylor coefficient at q=1
    # is a polynomial in k of degree <= i, checked at n distinct integers.
    for i in range(n):
        assert all(sum(v*comb(a+b*k, i) for a,b,v in F) == 0
                   for k in range(1, n+1))

    # Complete the very same layer test BETWEEN the previously tested rays.
    # Write h=A+x, k=A+1+x+y. All integers A<=h<k occur, with x,y>=0.
    # Then exactly the layers b<=j contribute, giving a polynomial of
    # total degree <= n-1 in x,y. Certify it in the bivariate Newton basis.
    bad_diffs, total, positive, negative_values = [], 0, 0, []
    for j in range(B):
        grid = {}
        for x in range(n+1):
            for y in range(n+1-x):
                k = A+1+x+y
                d = j*k+A+x
                grid[x,y] = sum(v*comb(n-1+d-a-b*k, n-1)
                                for a,b,v in F if b <= j)
                if grid[x,y] < 0:
                    negative_values.append((k,d,grid[x,y]))
        for p in range(n+1):
            for s in range(n+1-p):
                z = sum((-1)**(p+s-i-l)*comb(p,i)*comb(s,l)*grid[i,l]
                        for i in range(p+1) for l in range(s+1))
                if p+s == n:
                    assert z == 0
                else:
                    total += 1
                    positive += z > 0
                    if z < 0:
                        bad_diffs.append((j,p,s,z))
    print("r =", r, "numerator support =", len(F),
          "k<=A negative coefficients =", small_bad[:3],
          "identically zero at small k =", zero_k,
          "gap Newton coefficients (total,positive,negative) =",
          (total,positive,len(bad_diffs)),
          "first negative differences =", bad_diffs[:3],
          "negative gap samples =", negative_values[:3], flush=True)
```
