```python
from math import comb, factorial, prod

def vand(X):
    return prod(X[j]-X[i] for j in range(len(X)) for i in range(j))

def direct(I, J, q, d):
    # Extract [z^d] det[P_{i+j}(1;q*z,z)] by a division-free subset
    # determinant modulo B^(d+1). Every signed digit through d is < B/4.
    r, nmax, S = len(I), I[-1]+J[-1], sum(I)+sum(J)
    w = (4*factorial(r)*(1+S*nmax*max(1,q))**d).bit_length()
    B = 1 << w
    mask = (1 << (w*(d+1))) - 1
    E = [1]*(nmax+1)
    for n in range(2,nmax+1):
        for h in range(1,n):
            E[n] = (E[n]*(1+((h*q+n-h) << w))) & mask
    tab = [1]+[0]*((1 << r)-1)
    for cols in range(1,1 << r):
        i = I[cols.bit_count()-1]
        z, unused, sign = 0, cols, 1
        while unused:
            j = unused.bit_length()-1
            bit = 1 << j
            z += sign * tab[cols^bit] * E[i+J[j]]
            unused ^= bit
            sign = -sign
        tab[cols] = z & mask
    z = tab[-1]
    for _ in range(d+1):
        f = ((z+B//2) & (B-1)) - B//2
        z = (z-f) >> w
    return f

def predicted(I, J, q):
    r = len(I)
    R = comb(r, 2)
    T = 2*comb(r, 3)
    A, H = q+1, q
    u, v = [[t-m for m,t in enumerate(X)] for X in (I,J)]
    U, V = sum(u), sum(v)
    # The following expression is 4*r*(prod m!)*Q evaluated at (q,1).
    c0 = r*T*A**(R-3)*(2*A**4 + 4*H*A*A - H*H)
    c1 = 2*r*(r-1)*H*A**(R-1)*(U+V)
    N = sum(comb(y,2)+m*y for gap in (u,v) for m,y in enumerate(gap))
    c2 = 4*A**(R+1)*(r*N+U*V)
    div = 4*r*prod(factorial(i) for i in range(r))
    f, rem = divmod((c0+c1+c2)*vand(I)*vand(J),div)
    assert rem == 0
    return f

for r in range(3,10):
    d = comb(r,2)+1
    base = tuple(range(r))
    irregular = (tuple(m + m//2 + int(m>=r-2) for m in base),
                 tuple(4+m + 2*(m//3) + 2*int(m>=2) for m in base))
    for I,J in [(base, base), irregular]:
        for q in range(2, 2+d//2+1):
            # Both homogeneous shape polynomials are symmetric. These
            # q and their distinct reciprocals give more than d roots.
            f = direct(I,J,q,d)
            assert f == predicted(I,J,q), (r,I,J,q,f,predicted(I,J,q))
    print("r,d:",r,d,"both full shape polynomials agree;",
          "irregular [z^d] at (a,b)=(2,1):",predicted(*irregular,2),flush=True)
```
