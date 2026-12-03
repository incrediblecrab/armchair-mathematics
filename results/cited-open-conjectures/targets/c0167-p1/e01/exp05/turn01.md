```python
from math import isqrt
from itertools import product, combinations
from functools import lru_cache

D = 1 << 72

@lru_cache(maxsize=65536)
def term(n, p):
    # floor(D*n/sqrt(p)), including the multiplicity before rounding
    return isqrt((D*n)**2 // p)

def data(a, b, t, r):
    h, k, v = a+t, b+t, r+1
    z, w = h+r, k+r
    terms = [(t, z*w), (t*r, v*z), (t*r, v*w),
             (t*r*(r-1)//2, v*v)]
    for s, H, Z in [(a,h,z), (b,k,w)]:
        terms.extend([(s*(s-1)//2, (H-1)**2), (s*t, (H-1)*Z),
                      (t*(t-1)//2, Z*Z)])
    L = sum(term(n,p) for n,p in terms)
    # L/D <= R < (L+10)/D
    def above(X):
        # Number of signless Laplacian eigenvalues strictly above X/D.
        # Only used for X/D > 1; below that we only need q2 > 1.
        if X <= D:
            return 2
        u = X-D
        F = (X-h*D)*u-a*D*D
        H = (X-k*D)*u-b*D*D
        G = (X-(r+2)*D)*u-r*D*D
        C = t*(D*u)**2
        # det(y I + M), M = D^2*(X/D-1) times the leaf Schur complement
        coeff = (1, F+H+G, F*H+(F+H)*G-2*C, F*H*G-(F+H)*C)
        signs = [c > 0 for c in coeff if c]
        return sum(i != j for i,j in zip(signs,signs[1:])) + (t-1)*(G < 0)
    return L, above

def test(points):
    best = None
    count = ambiguous = 0
    for p in points:
        a,b,t,r = p
        L, above = data(*p)
        count += 1
        if above(L+D) >= 2:
            if above(L+10+D) >= 2:
                print("CERTIFIED COUNTEREXAMPLE (a,b,t,r)", p,
                      "D", D, "R numerator bounds", (L,L+10),
                      "roots above upper threshold", above(L+10+D), flush=True)
                return
            ambiguous += 1
        # Ignore points whose certified margin already exceeds the incumbent.
        if best and above(L+D-best[0]) < 2:
            continue
        lo, hi = D, 2*max(a+t,b+t,r+2)*D
        while hi-lo > 1:
            mid = (lo+hi)//2
            if above(mid) >= 2:
                lo = mid
            else:
                hi = mid
        lower, upper = L+D-hi, L+10+D-lo
        if best is None or upper < best[0]:
            best = (upper, lower, p)
    print("checked",count,"ambiguous",ambiguous,"best (a,b,t,r)",best[2],
          "certified gap numerator bounds",(best[1],best[0]),"denominator",D,flush=True)

print("Dense unequal-hub grid: 1 <= a < b <= 40, 2 <= t <= 20, 1 <= r <= 20")
test((a,b,t,r) for t,r in product(range(2,21),range(1,21))
     for a,b in combinations(range(1,41),2))

S = [1,2,3,5,10,30,100,1000,10**5,10**9,10**15]
T = [2,3,5,10,30,100,1000,10**5,10**9,10**15]
print("Multiscale: S =", S, "T =", T, "; a,r in S, t in T, b in S or a+1,a+2,2a")
test((a,b,t,r) for a,t,r in product(S,T,S)
     for b in sorted(set(S+[a+1,a+2,2*a])) if b>a)

print("Near-balanced r=1, t=2: (a,b)=(10^j,10^j+1)")
for j in [1,3,6,12,18]:
    test([(10**j,10**j+1,2,1)])
print("Connector-dominated: (a,b,t)=(1,2,2), r=10^j")
for j in [1,3,6,12,18]:
    test([(1,2,2,10**j)])
```
