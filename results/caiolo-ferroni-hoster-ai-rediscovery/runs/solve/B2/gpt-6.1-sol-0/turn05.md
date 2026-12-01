```python
import sympy as sp
from functools import lru_cache, reduce
from itertools import combinations
from math import comb, gcd, isqrt

x = sp.Symbol("x")

def subsets(U):
    U = tuple(U)
    for k in range(len(U) + 1):
        yield from combinations(U, k)

def flag_factory(q):
    @lru_cache(None)
    def gaussian(n, k):
        if not 0 <= k <= n:
            return 0
        num = den = 1
        for i in range(k):
            num *= q**(n-i) - 1
            den *= q**(k-i) - 1
        assert num % den == 0
        return num // den

    @lru_cache(None)
    def flag(d, n, S):
        if not S:
            return 1
        s = S[-1]
        return sum(gaussian(d, a)*comb(n, s-a)*flag(a, s-a, S[:-1])
                   for a in range(max(0, s-n), min(d, s)+1))
    return flag

def rank5_candidate(q, n=8):
    N = q**(n-4)
    B = q**(4*(n-4))
    A = flag_factory(q)
    alpha = {}
    for S in subsets(range(1, 5)):
        alpha[S] = A(n, N, S)
        if 4 in S:
            alpha[S] += B*(A(4, 1, S[:-1]) - A(4, 1, S))
    def beta(S):
        return sum((-1)**(len(S)-len(T))*alpha[T] for T in subsets(S))
    full = {1, 2, 3, 4}
    g = [beta((1,2,3,4)),
         sum(beta(tuple(sorted(full-{i}))) for i in (1,2,3)),
         beta((2,4))]
    p = sp.Poly(sum(g[i]*x**i*(1+x)**(4-2*i) for i in range(3)), x)
    return alpha, g, p

def prime_power(q):
    for p in range(2, q+1):
        if all(p%d for d in range(2, isqrt(p)+1)):
            t = q
            while t%p == 0:
                t //= p
            if t == 1:
                return True
    return False

hits = []
for q in range(2, 65):
    if not prime_power(q):
        continue
    a, g, p = rank5_candidate(q)
    D = g[1]**2 - 4*g[0]*g[2]
    print("q =", q, "gamma discriminant sign =", sp.sign(D))
    if D < 0:
        hits.append(((q**8-1)//(q-1)+q**4, q, 8))
for q in (2,3,4,5,7,8,9,11,13,16):
    for n in range(9,17):
        a, g, p = rank5_candidate(q,n)
        if g[1]**2 < 4*g[0]*g[2]:
            hits.append(((q**n-1)//(q-1)+q**(n-4), q, n))
            print("Additional failure q,n =",q,n)
            break

size, q, n = min(hits)
a, g, p = rank5_candidate(q,n)
content = reduce(gcd, map(int,p.all_coeffs()))
primitive = sp.Poly(p.as_expr()/content,x)
print("\nSELECTED q,n,N,ground-set-size =",q,n,q**(n-4),size)
print("gamma =",g)
print("flag f-vector =",sorted(a.items(),key=lambda z:(len(z[0]),z[0])))
print("polynomial =",p.as_expr())
print("content =",content)
print("primitive polynomial =",primitive.as_expr())
aa,bb,cc,_,_ = map(int,primitive.all_coeffs())
print("primitive y-quadratic discriminant =",bb*bb-4*aa*(cc-2*aa))
print("exact real-root count =",p.count_roots(-sp.oo,sp.oo))
```
