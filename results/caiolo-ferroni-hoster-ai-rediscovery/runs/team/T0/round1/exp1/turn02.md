```python
from math import comb

def uniform_gamma(r, n):
    # Proposition 6.9, independent of the flag inversion in the scan.
    a = comb(n-1, r-1)
    H = [a] + [0]*(r-1)
    eulerian = [1]
    for j in range(r-1):
        weight = comb(n,j)*comb(n-j-1,r-j-1)
        for k, v in enumerate(eulerian):
            for d in range(1,r-j):
                H[k+d] += weight*v
        if j == 0:
            continue
        eulerian = [(k+1)*(eulerian[k] if k < j else 0)
                    + (j+1-k)*(eulerian[k-1] if k else 0)
                    for k in range(j+1)]
    b = H[1] - (r-1)*a
    c = H[2] - comb(r-1,2)*a - (r-3)*b
    g = (a,b,c)
    assert H == [sum(v*comb(r-1-2*i,k-i) for i,v in enumerate(g)
                     if 0 <= k-i <= r-1-2*i) for k in range(r)]
    return g

def S(g):
    a,b,c = g
    return 4*b-16*a-c   # -16 G(-1/4)

def newton(f, base, degree):
    row = [f(base+j) for j in range(degree+1)]
    coeff = []
    while row:
        coeff.append(row[0])
        row = [b-a for a,b in zip(row,row[1:])]
    assert all(f(base+j) == sum(v*comb(j,k) for k,v in enumerate(coeff))
               for j in range(degree+1,degree+8))
    return coeff

for r in (5,6):
    e = uniform_gamma(r,r)
    print("rank",r,"uniform Boolean gamma",e,"S(Boolean)",S(e))
    for n,h,m in [(r+3,r+1,2 if r==5 else 5),(32,30,0)]:
        g = tuple(x-y-m*v for x,y,v in zip(uniform_gamma(r,n),uniform_gamma(r,h),e))
        print("profile subtraction check",n,h,m,g)

    # At the continuous packing cap, r times each functional equals F(n)-F(h).
    for name, L in [('a',lambda g:g[0]),('c',lambda g:g[2]),('S',S)]:
        def F(z):
            return r*L(uniform_gamma(r,z))-L(e)*comb(z,r-1)
        print("Newton coefficients delta F at z=r:",name,
              newton(lambda z:F(z+1)-F(z),r,r-2))

    # A shorter certificate, if S(U_r,z)/binom(z,r-1) increases.
    def W(z):
        return (z-r+2)*S(uniform_gamma(r,z+1))-(z+1)*S(uniform_gamma(r,z))
    print("Newton coefficients of normalized-increase numerator W at z=r:",
          newton(W,r,r-2))
```
