```python
from fractions import Fraction as Q
from math import comb
from collections import Counter

def sign(x):
    return (x > 0) - (x < 0)

def qsign(a, b, n):
    # Sign of a + b*sqrt(n), including square n and exact cancellation.
    if not b:
        return sign(a)
    if not a or sign(a) == sign(b):
        return sign(b)
    return sign(a) * sign(a*a - n*b*b)

def check(n, beta, k, weights, r, center):
    # Tangent at center evaluated at r. Setting center=r gives the original tau.
    d = n - ((k+r)**2 - (r-center)**2)/n
    a, b = d/(2*beta), d/(2*beta**2)
    assert a >= 0 and b >= 0
    gap = (1 << k)*beta
    W = 0
    U = V = Q(0)
    for j, w in enumerate(weights):
        z = abs(2*j-k+r)
        gap -= w*z
        if qsign(a-z, b, n) > 0:
            W += w
            U += w*z
            V += w*z*z
    if not d:
        return sign(gap), (gap, Q(0))
    # 2*T*2**k*(beta - E f_T) = -W*T**2 + 2*T*(gap+U) - V.
    A = -W*(a*a+n*b*b) + 2*a*(gap+U) - V
    B = -2*W*a*b + 2*b*(gap+U)
    return qsign(A, B, n), (A, B)

stats, depths, leaf_types = Counter(), Counter(), Counter()
unexpected_ties, unresolved, examples = [], [], []
for n in range(10, 99, 2):
    beta = Q(sum(comb(n,j)*abs(2*j-n) for j in range(n+1)), 1 << n)
    assert beta == Q(n*comb(n,n//2), 1 << n)
    cut = beta**2
    roots_before = stats["integer_intervals"]
    for k in range(cut.numerator//cut.denominator, n):
        weights = [comb(k,j) for j in range(k+1)]
        lo = max(Q(0), cut-k)
        stats["integer_intervals"] += 1
        stack = [(lo, Q(1), 0)]
        while stack:
            L, R, depth = stack.pop()
            mid = (L+R)/2
            # At ell=n the expectation is tight: use the tangent with T(n)=0.
            center = R if k+R == n else mid
            ends = [(r, check(n,beta,k,weights,r,center)[0]) for r in (L,R)]
            if min(s for _,s in ends) >= 0:
                depths[depth] += 1
                ties = sum(s == 0 for _,s in ends)
                leaf_types["terminal" if k == n-1 else "nonterminal", ties] += 1
                for r,s in ends:
                    if s == 0 and k+r < n-1:
                        unexpected_ties.append((n,k,r,check(n,beta,k,weights,r,r)[0]))
                continue
            stats["inconclusive_tangents"] += 1
            for r in (L,mid,R):
                s, coeff = check(n,beta,k,weights,r,r)
                if s < 0:
                    print("ORIGINAL strict crossing: n,k,r,beta =",n,k,r,beta)
                    print("2*tau*2**k*(beta-E f_tau) coefficients =",coeff)
                    raise SystemExit
            if depth == 12:
                unresolved.append((n,k,L,R))
            else:
                stack.extend([(L,mid,depth+1),(mid,R,depth+1)])
    stats["sizes"] += 1
    # On k=n-1, E|X| is affine for 0<=r<=1; check both endpoints.
    assert all(sum(w*abs(2*j-k+r) for j,w in enumerate(weights))
               == (1 << k)*beta for r in (0,1))
    # The tangent at n is (n-ell)*(beta+sqrt(n))/beta**2.
    assert qsign(beta**2-beta, Q(-1), n) >= 0
    if n in (10, 50, 98):
        examples.append((n,beta,stats["integer_intervals"]-roots_before))
print("totals:",dict(stats))
print("certified leaves by bisection depth:",dict(depths))
print("certified leaves by (region, number of tight tangent endpoints):",dict(leaf_types))
print("tight tangent endpoints below n-1:",len(unexpected_ties),unexpected_ties[:10])
print("unresolved:",len(unresolved),unresolved[:20])
print("examples (n, beta, integer intervals):",examples)
```
