```python
from functools import cache
from itertools import product
import sympy as sp

q = sp.Symbol("q")
Q = sp.Poly(q, q, domain=sp.ZZ)
ONE = Q**0
ZERO = ONE - ONE

@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return ZERO
    if k == 0 or k == n:
        return ONE
    return gaussian(n-1, k-1) + Q**k * gaussian(n-1, k)

@cache
def subflats(top, rank):
    a, b, c = top
    return tuple(
        ((i, j, k), gaussian(a, i)*gaussian(b, j)*gaussian(c, k)*Q**((i+j)*(c-k)))
        for i, j, k in product(range(a+1), range(b+1), range(c+1))
        if i+j+k == rank
    )

@cache
def flags(top, mask):
    if not mask:
        return ONE
    rank = mask.bit_length()
    rest = mask ^ (1 << (rank-1))
    return sum((n * flags(v, rest) for v, n in subflats(top, rank)), ZERO)

def gamma(top, through_atom=False):
    r = sum(top)
    f = []
    for mask in range(1 << (r-1)):
        if through_atom:
            a, b, c = top
            f.append(flags((a, b, c-1), mask >> 1) if mask & 1 else ZERO)
        else:
            f.append(flags(top, mask))
    # Boolean Mobius inversion: flag f-vector -> flag h-vector.
    for bit in range(r-1):
        for mask in range(len(f)):
            if mask & (1 << bit):
                f[mask] = f[mask] - f[mask ^ (1 << bit)]
    g = [ZERO] * ((r-1)//2+1)
    full = len(f)-1
    for s in range(1 << (r-2)):
        if not (s & (s << 1)):
            g[s.bit_count()] += f[full ^ s]
    return g

def show_gamma(label, g):
    print(label, [sp.factor(p.as_expr()) for p in g])

def evals(g, n):
    return [int(p.eval(n)) for p in g]

def shift_sign(p):
    coeff = p.shift(2).all_coeffs()
    return (p.degree(), min(coeff), max(coeff), p.eval(2))

a, b, c, d = G7 = gamma((2, 3, 2))
assert a == Q**15
D7 = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
show_gamma("rank 7 gamma (constant first)", G7)
print("D7(q+2): degree, min coefficient, max coefficient, constant", shift_sign(D7))
print("D7 real-root isolators with multiplicities", D7.intervals(eps=sp.Rational(1,1000)))
print("D7 factorization: content and (factor degree, multiplicity)",
      D7.content(), [(p.degree(), e) for p,e in D7.factor_list()[1]])
for n in (2, 3):
    print("rank 7 q, gamma, discriminant", n, evals(G7, n), D7.eval(n))

A = gamma((1, 3, 2))
B = gamma((1, 3, 2), through_atom=True)
assert A[0] == Q**12 and B[0] == Q**7
show_gamma("rank 6 gamma before deletion", A)
show_gamma("rank 6 gamma subtracted per atom", B)
a,b,c = A
u,v,w = B
d0 = b*b-4*a*c
d1 = -2*b*v+4*(a*w+c*u)
d2 = v*v-4*u*w
hi = Q-ONE
for name, p in (("quadratic coefficient", d2),
                ("derivative at m=1", d1+2*d2),
                ("derivative at m=q-1", d1+2*hi*d2),
                ("D at m=1", d0+d1+d2),
                ("D at m=q-1", d0+hi*d1+hi**2*d2),
                ("4*d2*D at unrestricted vertex", 4*d2*d0-d1**2)):
    print(name, "shift-by-2 profile", shift_sign(p))
for n in (2,3,5,7,11,101):
    e0,e1,e2 = (int(p.eval(n)) for p in (d0,d1,d2))
    candidates = {1,n-1}
    if e2 > 0:
        k = (-e1)//(2*e2)
        candidates.update(i for i in (k,k+1) if 1 <= i < n)
    delta,m = min((e0+i*e1+i*i*e2,i) for i in candidates)
    print("rank 6 q, minimizing m, gamma, discriminant", n,m,
          [x-m*y for x,y in zip(evals(A,n),evals(B,n))],delta)
```
