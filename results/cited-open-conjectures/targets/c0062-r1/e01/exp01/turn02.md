```python
from itertools import accumulate, combinations, permutations, product
from functools import cache
from math import comb, prod
import sympy as sp
from sympy.polys.rings import ring

R, q, t = ring("q,t", sp.ZZ)
rho = (3, 2, 1, 0)
edges = tuple(combinations(range(4), 2))
weyl = [(tuple(rho[i] for i in p), (-1)**sum(p[i] > p[j] for i,j in edges))
        for p in permutations(range(4))]

def cuts(a, b):
    return tuple(accumulate(x-y for x,y in zip(a,b)))[:3]

@cache
def delta(h, v):
    if min(v) < 0:
        return R.zero
    if h == len(edges):
        return R.one if not any(v) else R.zero
    i,j = edges[h]
    return sum(((R.one if a == 0 else (t-1)*t**(a-1)) *
                delta(h+1, tuple(x-a if i <= r < j else x for r,x in enumerate(v)))
                for a in range(min(v[i:j])+1)), R.zero)

def numerator(lam, mu):
    E = lambda b: sum(q**v*t**r for v,r in zip(b,rho))
    interval = sorted((b for b in product(range(lam[0]+1), repeat=4)
                       if sum(b) == sum(lam) and b == tuple(sorted(b,reverse=True))
                       and min(cuts(lam,b)) >= 0 and min(cuts(b,mu)) >= 0), reverse=True)
    U = {lam: prod((1-q**(v-j)*t**(1+sum(w >= j for w in lam[i+1:]))
                    for i,v in enumerate(lam) for j in range(1,v+1)), start=R.one)}
    for eta in interval[1:]:
        rhs = R.zero
        for u,s in weyl:
            g = tuple(x+y-z for x,y,z in zip(eta,rho,u))
            b = tuple(sorted(g,reverse=True))
            if b in U:
                rhs += s*U[b]*(sum(q**x*t**y for x,y in zip(g,u))-E(lam))
        U[eta] = rhs.exquo(E(lam)-E(eta))
    return sum((v*sum(delta(0,cuts(g,mu)) for g in set(permutations(b)))
                for b,v in U.items()), R.zero)

def differences1(f, p):
    vals = [f(x) for x in range(p+1)]
    return [sum((-1)**(a-i)*comb(a,i)*vals[i] for i in range(a+1))
            for a in range(p+1)]

def differences2(f, p):
    vals = {(i,j): f(i,j) for i in range(p+1) for j in range(p+1-i)}
    return [sum((-1)**(a+b-i-j)*comb(a,i)*comb(b,j)*vals[i,j]
                for i in range(a+1) for j in range(b+1))
            for a in range(p+1) for b in range(p+1-a)]

def certify(lam, mu):
    n = sum(lam)
    N = numerator(lam, mu)
    B = {(i,j): int(v) for (i,j),v in N.exquo((1-t)**4).items() if v}
    J, D = max(j for i,j in B), max(i for i,j in B)
    p = n-5  # binomial kernel degree after removing (1-t)^4

    # Vanishing moments imply (1-t)^(p+1) divides B(t^k,t) for every k.
    assert all(sum(c*i**a*j**b for (i,j),c in B.items()) == 0
               for a in range(p+1) for b in range(p+1-a))
    def coefficient(k, d):
        return sum(c*comb(p+d-k*i-j,p) for (i,j),c in B.items() if k*i+j <= d)

    print("pair",lam,mu,"deg_t B",J,"deg_q B",D,"kernel degree",p)
    finite_neg = [(k,d) for k in range(1,J+1) for d in range(D*k+J+1)
                  if coefficient(k,d) < 0]
    print("direct check k=1..%d, negative coefficients:" % J, finite_neg[:5])

    # For k>=J+1 write d=h*k+r with 0<=r<k.
    # On each cell below the set of included terms ki+j<=d is constant;
    # hence the function is a polynomial of total degree <=p.
    failures, cert, splits = [], [], 0
    for h in range(D+1):
        for r in range(J):
            v = differences1(lambda x: coefficient(J+1+x,h*(J+1+x)+r), p)
            cert.extend(v)
            if min(v) < 0:
                failures.append((h,r,min(v)))
        # For r>=J set r=J+x and k=J+1+x+y, x,y>=0 independently.
        def interior(x,y):
            k = J+1+x+y
            return coefficient(k,h*k+J+x)
        v = differences2(interior,p)
        if min(v) < 0:
            # Subdivide along x=y; each subcell is again a nonnegative quadrant.
            splits += 1
            v = (differences2(lambda a,b: interior(a+b,b),p) +
                 differences2(lambda a,b: interior(a,a+b+1),p))
        cert.extend(v)
        if min(v) < 0:
            failures.append((h,"interior",min(v)))
    print("Newton coefficients: total, positive, minimum, maximum, sum =",
          len(cert),sum(v>0 for v in cert),min(cert),max(cert),sum(cert))
    print("subdivided interiors:",splits,"failed cells:",failures)
    print("certified nonnegative for EVERY integer k>=1:",not finite_neg and not failures)

certify((4,3,1,0),(3,2,2,1))
certify((5,3,1,0),(3,3,2,1))
```
