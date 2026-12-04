```python
from fractions import Fraction as Q
from math import factorial

# Test the whole range beta >= 1/2 and all real f supported in [0,log 6].
# For v >= L/2, 2|C(v)| <= C(0): integrate 2|f(x)f(x+v)|
# <= f(x)^2 + f(x+v)^2 on [0,L-v]; its two images are disjoint a.e.
def exp_bounds(x):
    assert 0 <= x <= 2
    p = sum(x**j / factorial(j) for j in range(13))
    return p, p + x**13 / factorial(13) / (1 - x/14)

def U(x):
    return exp_bounds(x)[1]

assert U(Q(179,100)) < 6 < exp_bounds(Q(180,100))[0]
assert U(Q(1386,1000)) < 4
assert exp_bounds(Q(90,100))[0] > 2

# |exp(-beta*v)(exp(v)-2)| is largest at beta=1/2.
arch_units = 0
for j in range(180):
    l, r = Q(j,100), Q(j+1,100)
    e = 1/U(r/2)
    if j < 90:
        # Either sign of exp(v)-2. For the minus-sign branch use
        # exp(-v/2)+exp(v)-2 >= v/2+v^2/2.
        a = e*(1+l)/2
        n = 1/U(r) + 2*e - U(r/2)
        assert l or n >= 0
        b = min(a, n/(r if n >= 0 else l))
    else:
        # exp(v)>2, and |C(v)|/C(0) <= 1/2 here.
        n = 1/U(r) + e - U(r/2)/2
        b = n/(r if n >= 0 else l)
    if j == 179:
        b = min(0,b)
    arch_units += (b * (r-l) * 10**6).__floor__()

prime_upper = Q(0)
for n,k,u in [(2,1,708), (3,1,578), (4,2,500), (5,1,448)]:
    w = Q(u,1000)
    assert n*w*w >= 1
    prime_upper += w/k if n*n < 6 else w/(2*k)

arch = Q(arch_units, 10**6)
lower = Q(1386,1000) + arch - prime_upper
assert lower > 0
print("Uniform for beta >= 1/2; positive E1(log 6) tail omitted.")
print("arch lower:", arch, "prime upper:", prime_upper, "form / C(0) lower:", lower)
```
