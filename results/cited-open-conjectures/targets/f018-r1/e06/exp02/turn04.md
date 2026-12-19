```python
from math import comb, factorial
from functools import cache
from fractions import Fraction
import sympy as sp

@cache
def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

x = sp.Symbol("x")

def negroot_check(coeffs):
    p = sp.Poly.from_list(list(reversed(coeffs)), gens=x)
    if p.is_zero:
        return
    roots = p.intervals()
    assert sum(mult for _, mult in roots) == p.degree(), p
    assert all(hi <= 0 for (lo, hi), _ in roots), p

def phi_weights(N, d):
    L = 4*N-d
    w = [C(2*N,m)*sum(C(2*N,j)*C(2*N,d-m-j)*C(L+j,2*N)
                       for j in range(2*N+1))
         for m in range(min(2*N,d)+1)]
    return w, [a*(factorial(L+m)//factorial(m)) for m,a in enumerate(w)]

def finite_row(N, d, H, w):
    L = 4*N-d
    gamma = [sum(wm*C(m+t,m)*C(L+m,H-t) for m,wm in enumerate(w))
             for t in range(min(H,5*N)+1)]
    base = [C(5*N,t)*g for t,g in enumerate(gamma)]
    # Select i of the 3N ineligible labels; every other selected label is eligible.
    unshifted = [0]*(H+1)
    for i in range(min(3*N,H)+1):
        unshifted[H-i] = C(3*N,i)*sum(C(2*N,t-i)*gamma[t]
                                      for t in range(i,len(gamma)))
    row = [sum(unshifted[j]*C(j,q) for j in range(q,H+1)) for q in range(H+1)]
    return base, unshifted, row

# The all-N route: divide ordinary f_t by t!, so differentiation of f
# becomes Lambda = D x D. At a critical point r<0 of a simple-rooted
# negative-root polynomial p, r*p''(r) has the sign of p(r).
# Thus (a+Lambda)p is negative-real-rooted for a>=0, by interlacing.
# The input coefficients 1/(t!(t+c)!) have negative-rooted approximants:
# strip x^e from (1+D)^s x^(s+e), then scale and shift, e=abs(c).
def lambda_op(p):
    dp = p.diff()
    return dp + sp.Poly(x,x)*dp.diff()

for c in (-7,-2,0,3,9):
    s, e = 10, abs(c)
    p = sp.Poly(x**(s+e),x)
    for _ in range(s):
        p += p.diff()
    v = [Fraction(int(p.nth(e+j)),factorial(s+e)*s**j) for j in range(s+1)]
    assert v == [Fraction(C(s,j),factorial(e+j)*s**j) for j in range(s+1)]
    p = sp.Poly.from_list(v[::-1]+[0]*max(-c,0), gens=x)
    for a in (0,1,7,2,2):
        p = a*p + lambda_op(p)
        negroot_check(p.all_coeffs()[::-1])

for N in (1,2,3):
    nonempty = triples = sharp = 0
    best = None
    for d in range(4*N+1):
        w,B = phi_weights(N,d)
        negroot_check(B)
        for H in range(2,9*N+1):
            base, unshifted, row = finite_row(N,d,H,w)
            if not row[0]:
                continue
            nonempty += 1
            negroot_check(base)
            negroot_check(unshifted)
            degree = max(i for i,v in enumerate(row) if v)
            assert degree <= min(H,6*N)
            for q in range(1,degree):
                l,m,r = row[q-1:q+2]
                assert m*m*q*(degree-q) >= l*r*(q+1)*(degree-q+1)
                triples += 1
                ratio = Fraction(m*m,l*r)
                best = ratio if best is None else min(best,ratio)
                sharp += ratio == Fraction((3*N+1)**2,(3*N)**2)
    assert best == Fraction((3*N+1)**2,(3*N)**2)
    print("N, nonempty RR rows, triples, minimum ratio, equality count:",
          N, nonempty, triples, best, sharp, flush=True)

# The predicted sharp row for every N, including its absolute Laurent scale.
for N in (1,2,4,8,16,32):
    w,_ = phi_weights(N,0)
    _,_,a = finite_row(N,0,9*N,w)
    assert all(v == C(4*N,2*N)*C(6*N,q) for q,v in enumerate(a))
    q = 3*N
    if N == 4:
        print("sharp Laurent triple at N=4:",
              [C(2*N,N)*v for v in a[q-1:q+2]])
print("sharp boundary identity verified through N=32 on the listed powers")
```
