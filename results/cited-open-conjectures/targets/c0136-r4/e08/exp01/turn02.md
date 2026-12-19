```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial as F, prod
from sympy import primerange

K = 19

# After removing the free Gaussian, the off-diagonal heat equation gives
# (k+l) A[k,l] = (l+2)(l+1) A[k-1,l+2]/2 + sum_i u_i A[k-1,l-i]/i!.
# A[k,l] is the coefficient of t^k z^l. Temporarily set epsilon=1:
# a monomial of length n in A[k,l] has exactly k-n dispersion factors.
old = [{} for _ in range(2*K+1)]
old[0] = {(): Q(1)}
R = [old[0]]
for k in range(1, K+1):
    new = []
    for l in range(2*(K-k)+1):
        a = defaultdict(int)
        c = Q((l+2)*(l+1), 2)
        for mon, x in old[l+2].items():
            a[mon] += c*x
        for i in range(l+1):
            fi = F(i)
            for mon, x in old[l-i].items():
                a[tuple(sorted(mon+(i,)))] += x/fi
        new.append({m: x/(k+l) for m,x in a.items()})
    R.append(new[0])
    old = new

def dx(poly):
    ans = defaultdict(int)
    for m, x in poly.items():
        for i, count in Counter(m).items():
            t = list(m)
            t.remove(i)
            ans[tuple(sorted(t+[i+1]))] += count*x
    return dict(ans)

assert R[2] == {(0,0): Q(1,2), (2,): Q(1,12)}
for k in range(K):
    dr = dx(R[k])
    rhs = defaultdict(int)
    for m,x in dx(dx(dr)).items():
        rhs[m] += x/4
    for m,x in dr.items():
        rhs[(0,)+m] += 2*x
    for m,x in R[k].items():
        rhs[tuple(sorted(m+(1,)))] += x
    assert dict(rhs) == {m:(2*k+1)*x for m,x in dx(R[k+1]).items()}, k
print("R2 =", R[2], "R3 =", R[3])
print("Exact Lenard identities verified for k=0..", K-1,
      "; diagonal monomials checked:", sum(map(len,R)))

@cache
def budget(h):
    return prod(int(p)**(2*h//(p-1)) for p in primerange(5,2*h+2))

def vp(d,p):
    e = 0
    while d % p == 0:
        d //= p
        e += 1
    return e

# Independent tilted-bridge extraction of the constant and every linear jet.
# For d=a+2*b, use a means and b loops; j comes from the scalar exponential.
@cache
def bridge_linear(h,d):
    total = Q(0)
    for b in range(d//2+1):
        a = d-2*b
        v = a+b
        j = h-v
        if j >= 0:
            total += Q(F(v)**2, 24**j*F(j)*2**v*F(a)*F(b)*F(2*v+1))
    return total

shift_count = linear_count = 0
max5 = defaultdict(int)
for k, pol in enumerate(R):
    shifted = defaultdict(int)
    for mon, x in pol.items():
        h = k-len(mon)
        assert sum(mon) == 2*h
        count = Counter(mon)
        r = count.pop(1,0)
        other = tuple(i for i in mon if i != 1)
        dp = prod(F(c) for c in count.values())
        for m in range(r+1):
            jet = tuple(sorted(other+(1,)*m))
            shifted[h,jet] += x*dp*comb(r,m)*F(m)
    for (h,jet), x in shifted.items():
        d = x.denominator
        max5[h] = max(max5[h],vp(d,5))
        d //= 2**vp(d,2)*3**vp(d,3)
        assert budget(h) % d == 0, (k,h,jet,x)
        shift_count += 1
    for h in range(k+1):
        const = Q(1,24**h*F(h)) if k == 3*h else Q(0)
        assert shifted.get((h,()),0) == const
        for d in range(2*h+1):
            ref = bridge_linear(h,d) if k == 1+3*h-d else Q(0)
            assert shifted.get((h,(d,)),0) == ref, (k,h,d,ref)
            if ref:
                linear_count += 1
print("Shifted divided-power coefficients checked:", shift_count)
print("Nonzero linear coefficients independently recovered by Gaussian tilt:", linear_count)
print("Max 5-denominator exponent by h among R_0..R_19:",
      sorted(max5.items()))
```
