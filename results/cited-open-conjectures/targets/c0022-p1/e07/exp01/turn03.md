```python
from fractions import Fraction as F
from math import gcd, isqrt
from collections import Counter

# Exhaust the rational Leonard-beta case for bipartite graphs in these
# diameters, with NO cap on valency, order, or eigenvalue multiplicities.
#
# Since E(theta_1) is Q-first, its dual eigenvalues m*u_i decrease strictly.
# On the dual tridiagonal matrix the first nonconstant eigenvector is
# therefore the distance-one row: the adjacency eigenvalues in Q-order
# decrease strictly as well (the first-difference Perron argument).
# Bipartiteness then reflects that ordered spectrum about 0. For
# beta=q+1/q>2 it is proportional to q^(d-j)-q^j.
#
# A failure needs positive growing weight w. Turn 2's nonnegative
# projection residual gives w <= q/(q+q^d), the symmetric-gap value.
# The strict failure margin increases in w: its coefficient in g2 is
# n^2*p_n-(2n+1)*sum_{j<n}p_j>0, since p_j/j increases from p_1=1.
# At the symmetric value g_(d-1)/g_1=(q^(d-2)+q)/(q^(d-1)+1)<2/q.
# Thus failure forces q<2*n^2/(2*n+1)<n, n=d-2.
#
# For beta=p/r reduced, scale the central positive eigenvalue to 1.
# The valency in this scaling is a monic polynomial in beta of degree
# L=floor((d-1)/2), hence has reduced denominator r^L. Every eigenvalue
# is rational (ratios to k are rational), so all are integers and the
# central positive eigenvalue is a multiple of r^L.
# On the other hand w>0 implies k<[d]_q=(q^d-1)/(q-1) by turn 2.
# Dividing [d]_q by that monic polynomial gives q^L for odd d, and
# q^L*(q+1) for even d. Consequently r<q (odd), r<2*q (even, d>=13).
def half_sequence(p, r, L, first, second):
    a = [first, second]
    for _ in range(2, L+1):
        a.append(p*a[-1]-r*r*a[-2])
    return a

def scan(d):
    n, L = d-2, (d-1)//2
    count = Counter()
    survivors = []
    for r in range(1, (n if d%2 else 2*n)):
        for p in range(2*r+1, (n+1)*r):
            if gcd(p,r) != 1:
                continue
            count["bases"] += 1
            # Integer-scaled symmetric gaps from the central gap(s).
            v = half_sequence(p,r,L,2 if d%2 else 1,p if d%2 else p-r)
            half = [a*r**(L-j) for j,a in enumerate(v)]
            sym = half[::-1] + (half[1:] if d%2 else half)
            if n*n*sym[n] <= (2*n+1)*sum(sym[:n]):
                continue
            count["symmetric_failure"] += 1

            # k=h*K, theta1=h*T for a positive integer h.
            e = half_sequence(p,r,L,1,p+r if d%2 else p)
            K, T = e[-1], r*e[-2]
            # By (7), with a_i=0, mu=c2 must satisfy
            # X*h^2 + (mu*Y-B*K)*h + mu*B = 0.
            X = r*(K*K+T*T)-p*K*T
            Y, B = (p+r)*T-r*K, p+2*r
            assert X>0 and Y>0
            for mu in range(1, (B*K-1)//Y+1):
                count["mu_tested"] += 1
                b = B*K-mu*Y
                disc = b*b-4*X*mu*B
                if disc < 0:
                    continue
                a = isqrt(disc)
                if a*a != disc:
                    continue
                for num in {b-a,b+a}:
                    h, rem = divmod(num,2*X)
                    if rem or h<=0:
                        continue
                    count["integral_k_theta_mu"] += 1
                    k, theta, beta = h*K,h*T,F(p,r)
                    g = [F(1), F(theta+1,k-1)]
                    if g[1] > F(sym[1],sym[0]):
                        continue
                    for i in range(2,d):
                        g.append(beta*g[-1]-g[-2])
                    if min(g)<=0 or n*n*g[n] <= (2*n+1)*sum(g[:n]):
                        continue
                    count["actual_failure_before_full_array"] += 1
                    u = [F(1)]
                    for gap in g:
                        u.append(u[-1]-(1-F(theta,k))*gap)
                    c = [(theta*u[i]-k*u[i+1])/(u[i-1]-u[i+1])
                         for i in range(1,d)] + [F(k)]
                    assert c[0]==1 and c[1]==mu and theta*u[d]==k*u[d-1]
                    if any(x.denominator!=1 or not 1<=x<k for x in c[:-1]):
                        continue
                    count["integral_array"] += 1
                    survivors.append((str(beta),k,theta,tuple(map(int,c))))
    return count,survivors

total = Counter()
for d in range(13,25):
    c,hits = scan(d)
    total.update(c)
    print("d",d,dict(c),"surviving formal arrays",hits[:8],flush=True)
print("totals",dict(total))
```
