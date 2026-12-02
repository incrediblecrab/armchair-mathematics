```python
from math import comb, factorial

V = set(range(4097))
missing = [(2*j, 2*j+1) for j in range(224)]
paired = {v for edge in missing for v in edge}
assert len(paired) == 2*len(missing) and paired <= V
parts = [set(edge) for edge in missing] + [{v} for v in sorted(V - paired)]
child = [part - {0} for part in parts]
print("types (pairs, singletons):", [
    (sum(len(p) == 2 for p in g), sum(len(p) == 1 for p in g))
    for g in (parts, child)
])

d, r = len(V)-1, len(missing)
# Inside the complete-graph dilate, each oriented missing edge cuts off
# x_u-x_v > m. Fix the remaining coordinates y and let g be m minus the
# total positive mass. The cut counts exactly m >= ||y||_1 + 2g + 1.
# Its series is t(1+t)^(d-2)/(1-t)^(d+1); the cuts are disjoint.
delta = [comb(d,k)**2 - (2*r*comb(d-2,k-1) if 0 < k < d else 0)
         for k in range(d+1)]
assert delta == delta[::-1]
assert (d+1) + delta[1] == 1 + 2*(comb(len(V),2)-r)

# Evaluate the Ehrhart binomial sum directly, not the claimed recurrences.
# A jet stores coefficients of 1,h,h^2 at X=5+h as Gaussian integer pairs.
def multiply_linear(jet, a):
    out = []
    for k, (x,y) in enumerate(jet):
        p,q = jet[k-1] if k else (0,0)
        out.append((a*x-5*y-q, 5*x+a*y+p))
    return out

def remove_linear(jet, a):
    out = []
    for x,y in jet:
        p,q = out[-1] if out else (0,0)
        u,v = x+q, y-p
        re, er = divmod(a*u+5*v, a*a+25)
        im, ei = divmod(a*v-5*u, a*a+25)
        assert er == ei == 0
        out.append((re, im))
    return out

# B_k = 16^d d! binom((-8+iX)/16 + d-k, d).
B = [(1,0), (0,0), (0,0)]
for j in range(1, d+1):
    B = multiply_linear(B, 16*j-8)
real, imag = [0]*3, [0]*3
for k, weight in enumerate(delta):
    for j, (x,y) in enumerate(B):
        real[j] += weight*x
        imag[j] += weight*y
    if k < d:
        B = multiply_linear(remove_linear(B, 16*(d-k)-8), -16*k-8)
assert imag == [0,0,0]
s, p, q = real
assert s != 0
num, den = p*p - 2*s*q, s*s
print("sign at 5:", (s > 0) - (s < 0))
print("strict lower and upper numerators, denominator 2^20:",
      (2**20*num)//den, -((-2**20*num)//den))
print("floor at scale 1024:", (1024*num)//den)
prime = 1000000007
factor = 2*factorial(d)*pow(pow(2,d,prime), -1, prime) % prime
print("claimed normalization: F,F',F'' mod", prime,
      [factor*v % prime for v in (s,p,2*q)])
```
