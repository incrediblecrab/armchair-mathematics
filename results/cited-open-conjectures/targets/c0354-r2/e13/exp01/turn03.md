```python
from math import comb, prod
from functools import cache
from collections import Counter
import sympy as sp

# Check the spectrum of the joint-rank disjointness walk directly on actual hole sets.
z = sp.symbols("z")
for a, x in [(4, 1), (5, 2), (6, 2)]:
    sets = [H for H in range(1 << a) if H.bit_count() <= x]
    W = len(sets)
    K = sp.Matrix([
        [0 if H & J else sp.Rational(comb(a, J.bit_count()),
                                     W * comb(a-H.bit_count(), J.bit_count()))
         for J in sets] for H in sets
    ])
    assert K == K.T and K * sp.ones(W, 1) == sp.ones(W, 1)
    pred = z**(W-comb(a, x)) * (z-1)
    for i in range(1, x+1):
        lam = (-1)**i * sum(sp.Rational(comb(a,h)*comb(h,i), W*comb(a-h,i))
                             for h in range(i,x+1))
        pred *= (z-lam)**(comb(a,i)-comb(a,i-1))
    assert K.charpoly(z).as_poly() == sp.Poly(pred,z)
    print("actual hole-walk spectrum (a,x)", (a,x), sp.factor(pred), flush=True)

@cache
def rows(t,m):
    W,C = 1,1
    r = [(W,C)]
    for x in range(1,m+1):
        a = t+2*x
        C = C*(a-1)*(a-2)//(x*(a-x-1))
        W = 4*W+(t-1)*C//(a-1)
        r.append((W,C))
    return r

def scan(m,params):
    stats = Counter()
    for p,q in params:
        u,v = rows(p,m+1),rows(q,m+1)
        P = [2*u[x][0]*v[m-x][0] for x in range(m+1)]
        M = max(P)
        for x,Px in enumerate(P):
            stats["rectangles"] += 1
            k = m+1-x
            a,b = p+2*x,q+2*k-1
            if x*b <= k*a:
                continue
            W,C = u[x]
            D = v[k][1]
            r = D*k//b
            L = 2*v[k-1][0]-r
            # Hole-walk negative eigenvalue magnitude <= T = E[h]/(a-x).
            # Its Hoffman density bound T/(1+T) is N/F.
            N = a*(W-C)
            F = (a+p)*W+N
            if b*N <= k*F:
                joint = Px  # exact, attained by the second-block star
            else:
                joint = W*L+(W*D*N)//F
                # Check the adjacent-product certificate BEFORE integer rounding.
                assert (P[x-1]-W*L)*F >= W*D*N
            assert joint <= M
            if W*D*(x*b-k*a) < (M+1-Px)*a*b:
                continue
            h = x
            cnt = C*a//(a-x)
            E = 0
            while b*h > a*k:
                E += D*(cnt*h//a)-r*cnt
                cnt = cnt*h//(a-h+1)
                h -= 1
            if Px+E > M:
                stats["old_survivors"] += 1
                stats["B_star_certified_exact"] += b*N <= k*F
                stats["closed_by_adjacent_product"] += b*N > k*F
                if (m,p,q,x) == (64,7,32,12):
                    print("first survivor: (a,b,x,k) =", (a,b,x,k),
                          "bulk =",W*L,"exact boundary =",W*r,"total =",joint,
                          "M =",M,"old excess =",Px+E-M,
                          "T =",sp.Rational(N,F-N),"k/(b-k) =",sp.Rational(k,b-k),
                          flush=True)
    print("slack",2*m+1,dict(stats),flush=True)
    rows.cache_clear()

scan(4,((p,q) for p in range(2,181) for q in range(2,181)))
ts = (2,3,4,5,7,9,10,12,16,24,32,48,64,100,150)
for m in (20,32,48,64,96,128,192,256,384,512,768,1024):
    scan(m,((p,q) for p in ts for q in ts if p<=q))
```
