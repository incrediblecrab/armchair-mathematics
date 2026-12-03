```python
from math import isqrt, comb

# Extend to arbitrary one-sided splits at 46 <= n <= 199.
# Reflect so that k >= c, where c=m-b. First handle unequal endpoints.
# d=L-s is the distance from the k endpoint to the b site.
Q = 1 << 80
Q2 = Q*Q
epsden = 10**9
delta = (Q+epsden-1)//epsden
assert 6**15 > epsden  # C(7,n-14) gives G_n < 1/10^9 throughout.

# For k>=3 let x*=k/sqrt(k-1), z(x)=(x-sqrt(x^2-4))/2.
# All tested trees straddle x*: lambda2 < x* < lambda1.
# Deleting the middle site leaves finite endpoint brooms, dominated
# by the infinite k broom. Conversely take values z(x*)^i from the
# k endpoint to the middle, and at its b leaves and first forward
# neighbor take the middle value divided by x*. Set the k endpoint's
# leaves to 1/x* and everything else to zero. A v >= x* v, strictly
# at the middle since (b+1)/x* >= 2/x* > z(x*).
def zbox(t):
    assert t > 2*Q
    w = isqrt(t*t-4*Q2)
    return (t-w-1)//2, (t-w+1)//2

stats = [0,0]
for k in range(3,195):
    p = isqrt(k*k*Q2//(k-1))
    lo, hi = p-delta, p+delta+1
    _, zu = zbox(lo)
    zl, zh = zbox(hi)

    # If b>=k-1 the middle and its two length-two arms already have
    # radius > hi/Q. Such arms exist even when a neighboring site is
    # an endpoint, as each endpoint has at least one leaf.
    assert (hi*hi-(k-1)*Q2)*(hi*hi-Q2) < 2*hi*hi*Q2

    # Delete the k endpoint. At x=lo/Q the finite left path has
    # response < z(x). On the right start with r=x/(x^2-c), then
    # apply r -> 1/(x-r) a total of s-1 times. At maximal c=k-1
    # the initial r lies in [z,1/z), so these iterates decrease.
    c = k-1
    D = lo*lo-c*Q2
    assert D > Q2 and lo*Q2 >= zu*D and lo*zu < D
    # For every s>=2, use the first iterate and maximal b=k-2.
    # This positive central pivot certifies lambda2 < lo/Q.
    assert (lo*(lo-zu)-(k-2)*Q2)*(D-Q2) > D*Q2

    # For s=1 use the actual pair (b,c). At hi/Q the k endpoint
    # has response in [z,1/z); after any number of left handle steps
    # it is still >= z. Thus a negative pivot with z in place of
    # the left response implies lambda1 > hi/Q for EVERY d.
    D = hi*hi-k*Q2
    assert D > 0 and hi*Q2 >= zh*D and hi*zh < D
    for b in range(1,k-1):
        for c in range(1,min(k-1,196-k-b)+1):  # k+b+c+1+d+s <= 199
            if (lo*(lo-zu)-b*Q2)*(lo*lo-c*Q2) > lo*lo*Q2:
                stats[0] += 1
            else:
                assert (hi*(hi-zl)-b*Q2)*(hi*hi-c*Q2) < hi*hi*Q2, (k,b,c)
                stats[1] += 1

# k<=2: deleting the middle gives lambda2<=2. If R>2, Lemma 5.1
# gives g>1/162. Otherwise its radius-at-most-two classification
# and gap formulas give g>1/n^2 for these n.
assert 199**2 < epsden
# Count unequal-endpoint parameter tuples up to reflection.
def equal_labeled(n):
    return sum((n-2*k-2)*(n-2*k-3)//2 for k in range(1,(n-4)//2+1))
def unequal(n):
    u = comb(n-2,4)-equal_labeled(n)
    assert u%2==0
    return u//2

print("46..199, all unequal endpoints: certified gap > 1/10^9 > G_n")
print("unequal-endpoint tuples up to reflection:",sum(unequal(n) for n in range(46,200)))
print("s=1 low/high rejections for feasible (k,b,c) with 1<=b<=k-2:",stats)
```
