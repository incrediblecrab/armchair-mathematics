```python
from math import comb

K = 64

# In the gamma inversion, the absolute weights multiplying L(i-j) are
# B_j = [x^j](1+x)^(d+2)/(1-x)^(s+1-2i). Removing one factor of x
# from a monomial gives B_j <= B_1 B_{j-1}, and B_1 <= 18*n*r.
# Thus L(k)/L(k-1) > 18*n*r for 1 <= k <= i suffices by pairing terms.
#
# Inject old span triples into new ones by adding 1 to each span. The
# reverse spans then each gain 2. Each log binomial-ratio factor is
# log(1+c/(x+p)), convex in x; Jensen minimizes the product at equal
# spans. At step k the resulting ratio is at least (1+(r-1)/k)^(9*n).
def covers_tail(r, n):
    return (K+r-1)**(9*n) > 18*n*r * K**(9*n)

def counts(r, n, end):
    L = []
    for k in range(end+1):
        q = 3*k
        w = [(comb(a+r-1, r-1)*comb(q-a+2*r-1, 2*r-1))**n
             for a in range(q+1)]
        total = w[k]**3
        for a in range(k):
            p = q-a
            inner = sum(w[b]*w[p-b] for b in range(a+1, (p+1)//2))
            total += 3*w[a]*(w[a]*w[p-a] + 2*inner
                             + (0 if p%2 else w[p//2]**2))
        L.append(total)
    return L

cases = coefficients = max_n = max_d = last_r = 0
min_nonconstant = None
r = 2
while True:
    # For r >= K, (K+r-1)^9/r increases, so this covers every larger r.
    if r >= K and covers_tail(r, 1):
        break
    n = 1
    while not covers_tail(r, n):
        d = 2 + 3*n*(3*r-2)
        s = d+1-r
        m = min(K, s//2)
        L = counts(r, n, m)
        diff = [(-1)**j*comb(d+1,j) for j in range(m+1)]
        g = []
        for i in range(m+1):
            h = sum(diff[j]*L[i-j] for j in range(i+1))
            v = h - sum(comb(s-2*j,i-j)*g[j] for j in range(i))
            if v <= 0:
                print("NONPOSITIVE r,n,i,gamma =",r,n,i,v,flush=True)
                print("L[0..i] =",L[:i+1],"gamma[0..i-1] =",g)
                raise SystemExit
            g.append(v)
            if i and (min_nonconstant is None or v < min_nonconstant[0]):
                min_nonconstant = (v,r,n,i)
        cases += 1
        coefficients += len(g)
        last_r, max_n, max_d = r, max(n,max_n), max(d,max_d)
        n += 1
    # Once B^n > 18*n*r, B > 1+1/n since (1+1/n)^n < 3.
    # Hence B^m > 18*m*r persists for all m >= n.
    if r in (2,3,4,8,16,32,64):
        print("r",r,"direct n through",n-1,"analytic tail from",n,flush=True)
    r += 1
print("all r,n: gamma_i > 0 for 0 <= i <= min(64,floor(s/2))")
print("direct cases, coefficients, last r, max n, max d:",
      cases,coefficients,last_r,max_n,max_d)
print("analytic rectangle tail: all r >=",r,"all n >= 1")
print("direct minimum excluding gamma_0 (value,r,n,i):",min_nonconstant)
```
