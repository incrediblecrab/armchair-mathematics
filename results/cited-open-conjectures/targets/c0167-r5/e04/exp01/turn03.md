```python
from fractions import Fraction as F
from itertools import product

# Test whether the inertia screen plus the product test can exclude ALL
# multiplicities above a finite clique-size cutoff, including unequal ports.
# N=min(p,q). A putative failure has |p-q|<=3, L<(p+q+2)/2 and lambda3<1.
def ceiling(x):
    return -(-x.numerator // x.denominator)

def minority_bounds(B):
    # For one port bit let e be its majority bit on a side of size r,
    # and u its minority count. Its diagonal contribution after eliminating
    # the clique at x=1 is f=(u-2e)-(u-2e)^2/(r-2). The two contributions
    # must sum to <2/h <=2. Minimize each over r>=B, r>=2u.
    alpha = F(B-4, 2*(B-2))
    umax = ceiling(2 + (2 + F(2*B, B-2))/alpha) - 1
    # This truncation is exact: for u>=2, f>=alpha*(u-2);
    # the OTHER side always contributes at least -2B/(B-2).
    def lower(u, e):
        return u-2*e - F((u-2*e)**2, max(B,2*u)-2)
    possible = [(e,f,u,v) for e,f in product(range(2),repeat=2)
                for u,v in product(range(umax+1),repeat=2)
                if lower(u,e)+lower(v,f) < 2]
    return (max(u+v for e,f,u,v in possible),
            max(u for e,f,u,v in possible if e))

def certificate(B):
    U, M = minority_bounds(B)
    lmax = 3*U  # total number of nonanchor clique vertices on both sides
    if B <= max(lmax+2,M):
        return None
    # a counts port vertices adjacent to the two majority masks, with
    # double counting for overlap. Compress separately to a clique constant
    # and its port-neighbor count vector, dropping nonnegative port edges.
    # This gives sum_i h_i*(incidence_i/r)^2 < L_bound*(L_bound-r+1)/r.
    # The two numerators L_bound-r+1 sum to 4.
    amax = ceiling(4*(1+F(5,2*B))/(1-F(M,B))**2)-1
    worst = None
    for l,a in product(range(lmax+1),range(amax+1)):
        # In A+I remove anchor contrasts and port-twin contrasts (each
        # contributes zero to lambda*(lambda+1)). The quotient is
        # [D, sqrt(D)W; W' sqrt(D), K+W'W], D=diag(anchor counts).
        # K has zero l-by-l exception block and only three other rows/cols.
        # At each tail root beta=lambda+1<2, eliminate D-beta*I:
        # K-beta*(I+W'(D-beta*I)^(-1)W). Thus beta lies between the
        # corresponding ordered root nu of K and eta*nu, for either sign.
        eta = F(B-l-2,B+a-2)  # ||W||^2 <= l+a, D >= (B-l)I
        tau = 3-a              # tr K
        # tr(K^2)-tr(K)=2b. In the actual (uncompressed) port set, b is
        # the total Hamming distance to anchors + common anchor neighbors
        # + sum over port pairs of (actual join - predicted join)^2,
        # predicted join = number of anchors adjacent to both ports.
        # Consequently b>=l and b>=1 by connectivity.
        b = max(1,l)
        # sum_{nu<0}|nu| <= (sqrt(6 tr K^2)-tau)/2
        #                 <= (tr K^2 + 6 - 2*tau)/4.
        # The following lower bound on sum_tail lambda*(lambda+1)
        # is affine in b; hence the smallest permitted b suffices.
        slope = 2*eta**2 - (1-eta)/2
        if slope < 0:
            return None
        tail = eta**2*(2*b+tau) - tau - (1-eta)*F(2*b+6-tau,4)
        # 2[m-L(t+1)] = (L-t)(L-t-1) + sum_tail lambda*(lambda+1).
        bound = (tail-F(1,4))/2
        item = (bound,l,a)
        if worst is None or item < worst:
            worst = item
    return U,M,lmax,amax,worst

first = None
for B in range(24,129):
    result = certificate(B)
    if result and result[-1][0] > 0 and first is None:
        first = B
    if B in (32,48,64,96,128) or B == first:
        print("min clique size",B,"(max combined minorities per bit, max majority-side"
              " minority count, max exceptions, max weighted incidences, "
              "(uniform product-gap lower bound, worst l, worst a)):",result)
print("first certified cutoff in range:", first)
```
