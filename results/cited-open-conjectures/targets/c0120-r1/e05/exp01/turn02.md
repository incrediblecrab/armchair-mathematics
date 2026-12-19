```python
from math import comb, factorial
from fractions import Fraction
import sympy as sp

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def hit_slice(r, s, t, U, V, W, L):
    n = r+s+t
    assert U+V+W == n and min(U,V,W,L) >= 0
    # R[k] counts placements of k nonattacking rooks in the hit cells.
    R = [1] + [0]*n
    for i, width in enumerate([0]*r + [U]*s + [U+V]*t, 1):
        for k in range(min(i,width), 0, -1):
            R[k] += (width-k+1)*R[k-1]
    # Expand sum_k R[k](n-k)!(z-1)^k to count permutations by hits.
    H = [0]*(n+1)
    for k, count in enumerate(R):
        if count:
            v = count*factorial(n-k)
            for h in range(k+1):
                H[h] += (-1)**(k-h)*comb(k,h)*v
    den = factorial(U)*factorial(V)*factorial(W)
    assert sum(H) == factorial(n)
    out = {}
    for h,val in enumerate(H):
        assert val >= 0 and val % den == 0
        if val:
            j = h+W-t
            assert j >= 0
            if j >= L:
                out[j] = val//den*comb(j,L)
    return out

pairs = entries = 0
for r in range(25):
    for t in range(25):
        got = hit_slice(r,1,t,r,1,t,0)
        R,T = r+1,t+1
        for j in range(r+t+3):
            rhs = C(R,j)*C(T,j)*(R*T + j*(R*T-R-T))
            assert R*T*got.get(j,0) == rhs, (r,t,j)
            entries += 1
        pairs += 1
print("s=1 full-slice formula: power pairs, coefficient comparisons", pairs, entries)

for m in (1,2,4,8,16,32):
    p = hit_slice(2*m-1,1,2*m-1,2*m-1,1,2*m-1,0)
    x,y,z = [p[j] for j in (m-1,m,m+1)]
    delta = Fraction(m-1,m)
    B = comb(2*m,m)
    assert y == m*B**2
    assert (x,z) == tuple((m+sign*delta)*Fraction(m,m+1)**2*B**2
                           for sign in (-1,1))
    ratio = Fraction(y*y,x*z)
    assert ratio == Fraction(m+1,m)**4/(1-delta**2/m**2)
    print("m, exact R, m*(R-1):",m,ratio,m*(ratio-1))

# Off-axis case: nonzero binomial index and a negative shift j-h.
r,s,t,U,V,W,L = 7,5,8,8,7,5,3
p = hit_slice(r,s,t,U,V,W,L)
A,C0 = W-t,V-s
fixed = (A-r,L-s-C0-A,C0-t)
fs = [
    [(-1,0,0,0),(-1,-1,1,0),(0,-1,0,-1),(0,0,0,-1)],
    [(0,-1,0,0),(1,-1,-1,-1),(1,0,-1,-1),(0,0,-1,-1),(0,1,-1,-1)],
    [(0,0,-1,0),(-1,1,-1,0),(-1,0,0,0)]
]
D = {(0,0,0,0):1}
for f in [fs[0]]*r+[fs[1]]*s+[fs[2]]*t:
    E = {}
    for (a,b,c,d),v in D.items():
        for i,j,k,l in f:
            key = a+i,b+j,c+k,d+l
            E[key] = E.get(key,0)+v
    D = E
assert p == {-d:v for (a,b,c,d),v in D.items() if (a,b,c)==fixed}
z = sp.symbols("z")
Q = sp.Poly(sum(v*z**(j-min(p)) for j,v in p.items()),z)
nr = sum(mult*int(f.count_roots(-sp.oo,0)) for f,mult in Q.sqf_list()[1])
assert nr == Q.degree()
print("off-axis powers, fixed (a,b,c), full (j,A_j) list:",(r,s,t),fixed,sorted(p.items()))
print("negative roots with multiplicity after removing initial zero powers:",nr)
```
