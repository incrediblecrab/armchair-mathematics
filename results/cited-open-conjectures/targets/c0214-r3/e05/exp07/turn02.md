```python
from math import comb, factorial, lcm, prod
from fractions import Fraction
import numpy as np

def pfaff(A):
    prev = 1
    for i in range(0, len(A)-2, 2):
        pivot = A[i][i+1]
        assert pivot > 0
        for j in range(i+2, len(A)):
            for k in range(j+1, len(A)):
                A[j][k] = (pivot*A[j][k] - A[i][j]*A[i+1][k]
                           + A[i][k]*A[i+1][j]) // prev
        prev = pivot
    return A[-2][-1]

def middle_sum(t, h, p, m):
    # The t-1 intermediate strict partitions are columns of an ordinary
    # SSYT after reversing the chain and replacing v by b+1-v.
    # Its row lengths are ((t-1)^h, x_1,...,x_m, 0^p).
    # In the Weyl dimension formula the variable coordinates are the
    # distinct z_i=x_i+m-i. Sum their Vandermonde by the minor-sum Pfaffian.
    N = t + m - 2
    W = np.array([[comb(z,i)*comb(z+p,p)*comb(N-z+h,h) for i in range(m)]
                  for z in range(N+1)], dtype=object)
    prefix = W.cumsum(axis=0)
    B = (prefix-W).T @ W
    A = (B-B.T).tolist()
    if m % 2:
        for i in range(m):
            A[i].append(prefix[-1,i])
        A.append([0]*(m+1))
    return pfaff(A)

def mul_linear(a, r):
    return [r*a[0]] + [x+r*y for x,y in zip(a,a[1:])] + [a[-1]]

def from_values(vals):
    # Integer monomial coefficients, up to a common positive scale,
    # interpolated from consecutive rational values at t=1,2,...
    den = lcm(*(x.denominator for x in vals))
    v = [int(x*den) for x in vals]
    c = []
    while v:
        c.append(v[0])
        v = [y-x for x,y in zip(v,v[1:])]
    a, scale = [c[-1]], 1
    for k in range(len(c)-2, -1, -1):
        a = mul_linear(a, -1-k)
        scale *= k+1
        a[0] += scale*c[k]
    return a

def shift_minus_one(a):
    v = [a[-1]]
    for x in reversed(a[:-1]):
        v = mul_linear(v,-1)
        v[0] += x
    return v

def value(a,t):
    v = 0
    for x in reversed(a):
        v = t*v+x
    return v

def test(b,h,p):
    m = b-h-p
    D = b+m-2  # maximum rank, with the minimum in rank zero
    d = (b*(b+1)-h*(h+1)-p*(p+1))//2
    # For t=-r, 0<=r<m, at most m-1-r sites remain in the moment
    # matrix. Its even corank forces the following Pfaffian multiplicity.
    # For m-1<=r<=b-1 the reversed finite sums vanish: at each site
    # either binom(z+p,p) or binom(N-z+h,h) is zero.
    # Graded order reciprocity reflects the multiplicities about -D/2.
    forced = [r for r in range(D+1)
              for _ in range(1+min(r,m-1,D-r)//2)]
    fixed = [h+m+j-i-1 for i in range(1,h+1) for j in range(1,p+1)]
    e = d-len(fixed)-len(forced)
    assert e == (h+p)*(m//2)
    def residual(t):
        return Fraction(middle_sum(t,h,p,m), prod(t+r for r in forced))
    vals = [residual(t) for t in range(1,e+2)]
    a = from_values(vals)
    assert value(a,e+2)*vals[0] == value(a,1)*residual(e+2)
    for r in fixed+forced:
        a = mul_linear(a,r)
    scale = sum(a)
    linear = []
    ideals = sum(comb(b,k) for k in range(h,b-p+1))
    for s in range(3):
        assert len(a)-1 == d-s and a[0] == 0
        assert sum(a) == scale and value(a,2) == (ideals-s)*scale
        linear.append(Fraction(a[1],scale))
        if min(a[1:]) <= 0:
            mu,lam = list(range(h,0,-1)),list(range(b,p,-1))
            if s: mu[0] += 1
            if s==2: lam[-1] -= 1
            print("NONPOSITIVE", b,h,p,s,lam,mu,
                  [(j,Fraction(x,scale)) for j,x in enumerate(a) if j and x<=0],
                  flush=True)
            if min(a[1:])<0:
                raise SystemExit
        if s<2:
            shifted = shift_minus_one(a)
            a = [x-y for x,y in zip(a[:-1],shifted[:-1])]
    assert linear[2]-linear[1] == linear[1]-linear[0]
    return linear, 3*d-3

seed,_ = test(13,3,5)
assert seed == [Fraction(15349,239028075),Fraction(1719121,26771144400),
                Fraction(859577,13385572200)]
print("Seed verified independently by Weyl/Pfaffian; increment on either peel:",
      seed[1]-seed[0], flush=True)

sets = [(b,[(h,p) for h in range(2,b) for p in range(h+1,b-h-2)])
        for b in range(15,23)]
sets += [(b,[(2,3),(3,5),(2,b-5),(b//3,b-b//3-3)])
         for b in (25,30,36)]
total_shapes = total_coeff = increasing = 0
for b, pairs in sets:
    rows = []
    for h,p in dict.fromkeys(pairs):
        lin,n = test(b,h,p)
        rows.append((lin,h,p,n))
    total_shapes += 3*len(rows)
    total_coeff += sum(x[3] for x in rows)
    increasing += sum(x[0][1]>x[0][0] for x in rows)
    best = min((l[2],h,p) for l,h,p,_ in rows)
    inc = min((l[1]-l[0],h,p) for l,h,p,_ in rows)
    print("b, triples, positive degrees, least two-end linear (value,h,p), least peel gain:",
          b,len(rows),sum(x[3] for x in rows),best,inc,flush=True)
print("new shapes, positive degrees, triples with both peels strictly increasing:",
      total_shapes,total_coeff,increasing)
```
