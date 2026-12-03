```python
from functools import cache
from itertools import permutations, product
from math import prod
from sympy import ZZ, factor_list
from sympy.polys.rings import ring

R, q = ring("q", ZZ)
one, zero = R.one, R.zero
t = q**2

def schur_monomial(lam, weight):
    prefix = (0, weight[0], weight[0] + weight[1], sum(weight))

    @cache
    def tableaux(a):
        r = len(a)
        if r == 0:
            return one
        ans = zero
        # Removing the largest letter leaves an interlacing shape.
        for p in product(*(range(a[j+1], a[j]+1) for j in range(r-1))):
            size = sum(p)
            if r % 2:
                if size != prefix[r//2]:
                    continue
                ans += tableaux(p)
            elif size >= prefix[r//2-1]:
                ans += q**(sum(a)-size) * tableaux(p)
        return ans

    return tableaux(lam)

def forward(h):
    return t if h == 0 else t-one

def backward(h):
    return one if h == 0 else one-t

def D_entry(beta, nu):
    ans = zero
    for a in set(permutations(nu)):
        u, v = a[0]-beta[0], beta[2]-a[2]
        if min(u, v) < 0:
            continue
        # Expand in y2/y1 and y3/y2. The y3/y1 root uses both.
        if u >= v:
            ans += q**a[0] * forward(u-v) * forward(v)
        ans += q**a[1] * backward(u) * forward(v)
        if v >= u:
            ans += q**a[2] * backward(u) * backward(v-u)
    return ans

for m in (2, 3, 4):
    mu = (6*m, 4*m, 2*m)
    lam = (3*m+1, 3*m+1, 2*m, 2*m, m-1, m-1)
    n = sum(mu)
    I = [(mu[0]+u, mu[1]+v-u, mu[2]-v)
         for u, v in product(range(3), repeat=2)]
    assert all(a >= b >= c >= 0 for a,b,c in I)
    S = [schur_monomial(lam, a) for a in I]
    assert S[-1] == q**(6*m)
    D = [[D_entry(beta, nu) for nu in I] for beta in I]
    E = [q**(a+4) + q**(b+2) + q**c for a,b,c in I]
    assert all(D[i][i] == E[i] for i in range(9))

    w, den = S, one
    for e in E[1:]:
        w = [sum((d*x for d,x in zip(row,w) if d and x), zero) - e*y
             for row,y in zip(D,w)]
        den *= E[0]-e
    num = w[0]
    hooks = [a-j+1 + 2*sum(b >= j for b in mu[i+1:])
             for i,a in enumerate(mu) for j in range(1,a+1)]
    H = prod((sum((q**i for i in range(h)), zero) for h in hooks), start=one)
    C = (num*H).exquo(den)
    assert C*den == num*H
    lo = min(d for (d,) in C)
    hi = max(d for (d,) in C)
    coeff = [int(C.get((d,), 0)) for d in range(lo, hi+1)]
    assert lo+hi == n+sum(h-1 for h in hooks) and coeff == coeff[::-1]
    g = num.gcd(den)
    print("m,mu,lambda:", m, mu, lam)
    print("b numerator and denominator factorizations:",
          factor_list(num.exquo(g).as_expr()), factor_list(den.exquo(g).as_expr()))
    print("support endpoints, interior zeros, minimum on interval:",
          lo, hi, coeff.count(0), min(coeff))
    print("first 8 coefficients:", coeff[:8], "value at 1:", sum(coeff))
    print("negative coefficients:", [(lo+i,c) for i,c in enumerate(coeff) if c < 0])
```
