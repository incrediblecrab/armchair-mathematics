```python
from functools import lru_cache
from math import isqrt

# Exact screening without subtracting nearly coincident roots.
# Put x0 = sqrt(y)+1/sqrt(y), where h(x0)=sqrt(y). There is a unique
# y>1: a/(y+1)+b*(y+1)/(y*y+y+1) is decreasing, from >1 to 0.
D = 4096

@lru_cache(None)
def y_bracket(a, b):
    lo, hi = D, (a+b)*D
    def sign(u):
        return (u+(1-a)*D)*(u*u+u*D+D*D) - b*D*(u+D)**2
    assert sign(lo) < 0 < sign(hi)
    while hi-lo > 1:
        mid = (hi+lo)//2
        if sign(mid) <= 0:
            lo = mid
        else:
            hi = mid
    return lo, hi

# At x0 all deleted blocks have radius <2<x0. With q=1/sqrt(y),
# L=m-1, the symmetric hub Schur eigenvalue is
# F(x0)=-(1-q*q)*q**(m-2)/(1+q**L); the antisymmetric one is positive.
# Inertia therefore puts lambda2 < x0 < lambda1. F(lambda1)=0 and F
# is increasing and concave above 2 (resolvent of the deleted blocks).
# Thus gap > -F(x0)/F'(x0).
#
# The arms contribute -h'(x0) <= (5/3)*h(x0)/x0 < 5/3.
# The path contribution to F'-1 is half the sum of the squares of
# (q**j+q**(L-j))/(1+q**L), 1<=j<L. By (s+t)^2<=2(s^2+t^2)
# it is at most 2/(y-1). Hence F' < 8/3 + 2/(y-1).
# Bound 1+q**L by 1+y^-2 for m>=5, by 2 otherwise.
@lru_cache(None)
def coefficient(a, b, long_path):
    l, u = y_bracket(a, b)
    if long_path:
        A, B = 3*l*(l-D)**2, (l*l+D*D)*(8*l-2*D)
    else:
        A, B = 3*(l-D)**2, 2*l*(8*l-2*D)
    return A*A, B*B, u

bands = [(10,20),(21,30),(31,40),(41,60),(61,100),(101,150),(151,199)]
stats = {r: [0, 0, None] for r in bands}
misses = []
for n in range(10, 200):
    # Theorem 3.1 gives g(C(k,n-2k))^2 <= 1/V.
    V, k = max(((j-1)**(n-2*j-2), j) for j in range(3, (n-2)//2+1))
    stat = next(stats[r] for r in bands if r[0] <= n <= r[1])
    for b in range(2, (n-2)//4+1):
        for a in range((n-4*b-2)//2+1):
            m = n-4*b-2*a
            A2, B2, u = coefficient(a, b, m>=5)
            # Exact lower bound on squared family/comet gap ratio.
            num = (A2*V) << (12*(m-2))
            den = B2 * u**(m-2)
            stat[0] += 1
            if num < den:
                misses.append((n,m,a,b,k))
                stat[1] += 1
            score = isqrt(10**6*num//den)
            row = (score,n,m,a,b,k)
            if stat[2] is None or row < stat[2]:
                stat[2] = row

print("orders: (tested, unresolved, weakest certified ratio in thousandths with n,m,a,b,k)")
for r in bands:
    print(r, stats[r])
print("total tested:", sum(s[0] for s in stats.values()))
print("unresolved (n,m,a,b,k):", len(misses), misses[:80])
```
