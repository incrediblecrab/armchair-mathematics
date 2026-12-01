```python
from math import comb, factorial

def parts(d, r):
    pairs = [(2*j, 2*j+1) for j in range(r)]
    used = {v for pair in pairs for v in pair}
    assert len(used) == 2*r and used <= set(range(d+1))
    return pairs + [(v,) for v in range(d+1) if v not in used]

# Newton coefficients: 2H(s) = sum_k b[k] binom(s,k).
def coefficients(d, r):
    for k in range(d+1):
        u = comb(d, k)
        # Complete graph: transform h*_j = binom(d,j)^2 by Vandermonde.
        complete = u * comb(d+k, k)
        # Each missing pair removes 2t(1+t)^(d-2)/(1-t)^(d+1)
        # from the series, i.e. half the difference of the dimension d
        # and dimension d-2 cross-polytope series.
        yield 2*complete - r*(1 << k)*(u - comb(d-2, k))

# Small independent check by taking sums of actual signed edge vectors.
ps = parts(4, 2)
edges = [tuple(int(h == u)-int(h == v) for h in range(5))
         for p in ps for q in ps if p != q for u in p for v in q]
points = {(0,)*5}
b = list(coefficients(4, 2))
for m in range(5):
    assert 2*len(points) == sum(v*comb(m,k) for k,v in enumerate(b))
    if m < 4:
        points |= {tuple(a+b for a,b in zip(x,e)) for x in points for e in edges}

ps = parts(4096, 224)
d = sum(map(len, ps))-1
r = sum(len(p) == 2 for p in ps)
child = [tuple(v for v in p if v != 0) for p in ps]
print("parent and child (pairs,singletons):",
      [(sum(len(p)==2 for p in g), sum(len(p)==1 for p in g)) for g in (ps,child)])

# Integer Gaussian Horner evaluation, using no proposed a_j or c_j.
# S(X) = 2 * 16^d * d! * H((-8+iX)/16).
# Store real and imaginary parts of S, S', S'' at X=5.
b = list(coefficients(d, r))
u,v, p,q, h,j = b[-1],0, 0,0, 0,0
scale = 1
for k in reversed(range(d)):
    scale *= 16*(k+1)
    z = -8-16*k
    u,v,p,q,h,j = (
        z*u-5*v + scale*b[k], 5*u+z*v,
        z*p-5*q-v, 5*p+z*q+u,
        z*h-5*j-2*q, 5*h+z*j+2*p
    )
assert v == q == j == 0 and u != 0
num, den = p*p-u*h, u*u
print("sign S(5):", (u > 0)-(u < 0))
for scale in (1024, 1048576):
    floor, rem = divmod(scale*num, den)
    print("scale, floor, strict lower bound:", scale, floor, rem != 0)
```
