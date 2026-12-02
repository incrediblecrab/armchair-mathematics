```python
from math import isqrt
from functools import lru_cache

Q = 1 << 160

@lru_cache(maxsize=65536)
def weight(d):
    # weight(d)/Q <= 1/sqrt(d) < (weight(d)+1)/Q
    return isqrt((Q * Q) // d)

def half(k, u):
    v = k - u
    return (u*(u-1)//2 * weight(k*k)
            + v*(v-1)//2 * weight((k-1)**2)
            + u*v * weight(k*(k-1))
            + u * weight(k*(u+1)))

def below_second(k, s, t, z):
    # Is z/Q strictly below the second eigenvalue of A+I?
    h = z - k*Q
    if h <= 0:
        return True  # both Schur eigenvalues tend to +infinity at k+
    den = Q*z*h
    base = (Q-z)*z*h
    def numerator(u):
        return base + Q*Q*u*(h + Q*u)
    p = numerator(s)
    return p > 0 and p*numerator(t) > den*den

def gap_interval(k, s, t, rlo):
    lo, hi = k*Q, (k+2)*Q
    while hi-lo > 1:
        mid = (lo+hi)//2
        if below_second(k, s, t, mid):
            lo = mid
        else:
            hi = mid
    m = k*(k-1) + s+t+1
    return rlo-hi, rlo+m-lo  # bounds on Q*(R-lambda2-1)

def scaled_band(k, a, b):
    # Integer endpoints enclosing 10^6 * k * gap.
    return (10**6*k*a//Q, -((-10**6*k*b)//Q))

tested = 0
minimizers = {}
ambiguous = []
separator_failures = []
for k in range(3, 129):
    halves = [0] + [half(k,u) for u in range(1,k+1)]
    def rlower(s,t):
        return halves[s] + halves[t] + weight((s+1)*(t+1))
    best = (k-1, k)  # start with one missing attachment
    a,b = gap_interval(k, *best, rlower(*best))
    for s in range(1,k):
        for t in range(s,k+1):
            tested += 1
            r = rlower(s,t)
            # Test the stronger rational separator lambda2+1 < k+s/k < R.
            # At x=k+s/k, the numerator of e_s(x) after multiplication
            # by x is -(1-s/k)*(k*(k-1)-s/k).
            if k*r <= (k*k+s)*Q:
                separator_failures.append((k,s,t))
            if (s,t) == best:
                continue
            if not below_second(k,s,t,r-b-1):
                continue  # this gap is strictly larger than the incumbent
            c,d = gap_interval(k,s,t,r)
            if d < a:
                best,a,b = (s,t),c,d
            elif c <= b:
                ambiguous.append((k,best,(s,t)))
    minimizers.setdefault((k-best[0], k-best[1]), []).append(k)
    if k in (3,4,8,16,32,64,128):
        print("k, minimizer, band for 10^6*k*gap:", k,best,scaled_band(k,a,b))

print("exhaustive triples:",tested)
print("separator failures:",len(separator_failures),separator_failures[:5])
print("unresolved minimum comparisons:",len(ambiguous),ambiguous[:5])
print("minimizing deficits (first k, last k, count):",
      {d:(ks[0],ks[-1],len(ks)) for d,ks in minimizers.items()})
for k in (10**3, 10**6, 10**9):
    for ds,dt in ((1,0),(1,1),(2,0),(2,1),(2,2)):
        s,t = k-ds,k-dt
        r = half(k,s)+half(k,t)+weight((s+1)*(t+1))
        print("k, deficits, band for 10^6*k*gap:",
              k,(ds,dt),scaled_band(k,*gap_interval(k,s,t,r)))
```
