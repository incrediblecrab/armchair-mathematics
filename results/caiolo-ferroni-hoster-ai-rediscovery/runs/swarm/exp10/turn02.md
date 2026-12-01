```python
from math import comb, factorial, prod
from functools import cache
import sympy as s

# Work formally in QQ[u], where q = 2+u. Rows index powers of v = m-2.
u = s.Symbol("u")
q = s.Poly(u+2, u, domain=s.QQ)
one, zero = q**0, q-q

def symbolic_gamma(d, w):
    P = [sum((q**i for i in range(k)), zero) for k in range(d+1)]

    @cache
    def gaussian(n, k):
        if k == 0 or k == n:
            return one
        return gaussian(n-1,k-1) + q**k * gaussian(n-1,k)

    I = [[zero]*(w+1) for _ in range(d+1)]
    for a in range(d+1):
        for h in range(min(a,w)+1):
            I[a][h] = (
                prod((P[w]-P[i] for i in range(h)), start=one)
                * prod((P[d]-P[i] for i in range(h,a)), start=one)
            ).mul_ground(s.Rational(comb(a,h)*2**(a-h), factorial(a)))

    f = []
    for mask in range(1<<d):
        ranks = [i+1 for i in range(d) if mask & (1<<i)]
        row = [zero]*(w+1)
        for k in range(len(ranks)+1):
            thin = ranks[:k]
            a = thin[-1] if thin else 0
            c = one.mul_ground(prod(comb(j,i) for i,j in zip(thin,thin[1:])))
            prev = a
            for b in ranks[k:]:
                dim = b-1
                if dim < max(1,prev):
                    c = zero
                    break
                c *= gaussian(d-prev,dim-prev)
                prev = dim
            for h in range(min(a,w)+1):
                row[h] += c*I[a][h]
        f.append(row)
    for i in range(d):
        for mask in range(1<<d):
            if mask & (1<<i):
                f[mask] = [p-r for p,r in zip(f[mask],f[mask^(1<<i)])]
    G = [[zero]*(w+1) for _ in range(1+d//2)]
    for S in range(1<<(d-1)):
        if not (S & (S<<1)):
            j = S.bit_count()
            G[j] = [p+r for p,r in zip(G[j],f[((1<<d)-1)^S])]
    return G

for d,w in [(5,2),(6,3)]:
    G = symbolic_gamma(d,w)
    print("\n(d,w) =", (d,w))
    print("gamma at (q,m)=(2,4):", [sum(p.eval(0)*2**h for h,p in enumerate(row)) for row in G])
    print("gamma at (q,m)=(3,4):", [sum(p.eval(1)*2**h for h,p in enumerate(row)) for row in G])
    print("leading gamma ratios as q -> infinity for fixed m:",
          [row[0].LC()/G[0][0].LC() for row in G])
    # At each endpoint, certify the sign over the entire quadrant u,v >= 0.
    endpoints = [(-1,1),(-1,8),(0,1)]
    if d == 6:
        endpoints.insert(0,(-5,1))
    for k,(a,b) in enumerate(endpoints):
        sign = (-1)**(len(endpoints)-1-k)
        polys = [sum((row[h].mul_ground(sign*a**j*b**(d//2-j))
                      for j,row in enumerate(G)), zero) for h in range(w+1)]
        degrees = [p.degree() for p in polys]
        coeffs = [c for p in polys for c in p.all_coeffs()]
        print("t =",s.Rational(a,b),"; expected sign =",sign,
              "; degrees by v-power =",degrees,
              "; strictly positive signed coeffs =",sum(1 for c in coeffs if c>0),
              "of",len(coeffs),"; smallest signed coeff after clearing b =",min(coeffs))
```
