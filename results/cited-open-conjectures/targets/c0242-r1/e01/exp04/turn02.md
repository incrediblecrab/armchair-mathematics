```python
from fractions import Fraction as Q
from math import perm, factorial, log1p

# Prove a tail cutoff in b, then search the finite interval below it.
# Write M=m+1, x=a+1/2, d=v/2, T=b+(v+1)/2, v=c-b.
# L(i,j) = log(((2j+1)/(2i+1))/R(i,j)) = 2 sum atanh(k/M), i<k<=j.
e3lo = sum((Q(3**k, factorial(k)) for k in range(37)), Q(0))
e3hi = e3lo + Q(3**37, factorial(37)) / (1-Q(3,38))

def tail_excluded(a, v, B):
    # Bounds are uniform over b >= B. No floating-point decisions.
    x, d, T0 = Q(2*a+1, 2), Q(v, 2), Q(2*B+v+1, 2)
    X, D = x/T0, d/T0
    if X+D >= 1:
        return False

    # At the first equality, L(b,c) = 2 sum_{s=0,+x,-x} atanh(d/(T+s)).
    # Thus 3 <= L(b,c)*T/v <= A, using t <= atanh(t) <= t/(1-t^2).
    A = (1 + 2/(1-X*X)) / (1-(D/(1-X))**2)
    # sum_{b<k<=c} k = v*T gives M/T^2 >= 2/A, hence c/M <= K.
    K = (1+D)*A/(2*T0)
    if K >= 1:
        return False

    # At both equalities E=L(a,b)+L(a,c). The linear terms in the two
    # atanh sums total 2*(T^2+d^2-x^2)/M.
    Elo = 3*(1-K*K)*(1-X*X)
    Ehi = A*(1+D*D)/(1-K*K)
    # The required exp(E) is
    # (2v/x)^2*(1-(d/T)^2)/[(1-((d+x)/T)^2)*(1-((d-x)/T)^2)].
    coeff = (2*v/x)**2
    target_lo = coeff*(1-D*D)
    target_hi = coeff/((1-(D+X)**2)*(1-(D-X)**2))
    if e3lo*(1-(3-Elo)) > target_hi:
        return True
    return Ehi < 4 and e3hi < target_lo*(1-(Ehi-3))

def first_test(a, b, v):
    c = b+v
    ab, bc = (b-a)*(b+a+1), v*(b+c+1)
    A, B = (2*c+1)*(ab+bc), (2*b+1)*ab
    def cmp(m):
        return A*perm(m-b,v) - B*perm(m+c+1,v)

    floor_m = max(4097, c+1)
    # The linear atanh estimate only seeds the search; signs are exact.
    guess = max(floor_m, int(v*(2*b+v+1)/log1p((A-B)/B))-1)
    z = cmp(guess)
    if z == 0:
        return guess
    if z < 0:
        lo, step = guess, 1
        hi = lo+step
        while cmp(hi) < 0:
            lo, step = hi, 2*step
            hi = lo+step
    else:
        if guess == floor_m:
            return None
        hi, step = guess, 1
        lo = max(floor_m, hi-step)
        while True:
            z = cmp(lo)
            if z == 0:
                return lo
            if z < 0:
                break
            if lo == floor_m:
                return None
            hi, step = lo, 2*step
            lo = max(floor_m, hi-step)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if cmp(mid) < 0:
            lo = mid
        else:
            hi = mid
    return hi if cmp(hi) == 0 else None

def exact_hit(m, a, b, c):
    def ratio(i,j):
        return Q((2*j+1)*perm(m-i,j-i), (2*i+1)*perm(m+j+1,j-i))
    rab, rbc = ratio(a,b), ratio(b,c)
    ab, bc = (b-a)*(b+a+1), (c-b)*(c+b+1)
    assert rbc == Q(ab,ab+bc)
    if rab != Q(ab+bc,bc):
        return False
    moments = []
    for j in range(5):
        val = sum((-1)**((m+s)%2)*(1+(-1)**j)*w
                  * Q((m+s+1)*s**j-(m-s)*(s+1)**j,2*s+1)
                  for s,w in ((a,1/rab),(b,Q(1)),(c,rbc)))
        moments.append(val)
    assert moments[:4] == [0]*4 and moments[4] != 0
    print("HIT (m,a,b,c), Rab, Rbc, centered moments / w_b:",
          (m,a,b,c), rab, rbc, list(map(str,moments)), flush=True)
    return True

for vmin, vmax in [(3,31),(33,63),(65,95)]:
    cutoffs = checked = ceiling = first_eq = both = 0
    max_tail = (0,0,0)
    for v in range(vmin,vmax+1,2):
        for a in range(1,2*v):  # Larger a excluded by the Rab ceiling (turn 1).
            B = a+97          # u=b-a <=95 already exhausted in turn 1.
            while not tail_excluded(a,v,B):
                B *= 2
            cutoffs += 1
            max_tail = max(max_tail,(B,a,v))
            for b in range(a+97,B,2):
                c = b+v
                ab, bc = (b-a)*(b+a+1), v*(b+c+1)
                if (2*b+1)*bc <= (2*a+1)*(ab+bc):
                    ceiling += 1
                    continue
                checked += 1
                m = first_test(a,b,v)
                if m is not None:
                    first_eq += 1
                    both += exact_hit(m,a,b,c)
    print("outer gap", (vmin,vmax), "tail proofs",cutoffs,
          "largest (B,a,v)",max_tail, "finite triples excluded by ceiling",ceiling,
          "finite triples root-tested",checked, "Rbc exact",first_eq,
          "both exact",both, flush=True)
```
