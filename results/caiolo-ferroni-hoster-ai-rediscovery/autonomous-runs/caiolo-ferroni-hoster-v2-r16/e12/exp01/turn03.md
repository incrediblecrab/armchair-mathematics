```python
from math import comb, prod, isqrt

# Pointwise test, not a mean: adding any points of J to a spanning affine
# restriction can only increase B. Also A,C cannot exceed those of full PG.
# This follows coefficientwise in gamma from the rank-preserving deletion
# formula (6.6). Seek a lower bound for B that depends only on b.
def affine_bound(q):
    k = q**4
    h1,h2,h3 = (sum(q**j for j in range(d)) for d in (4,3,2))
    p = (q*q+1)*h2                   # affine planes through a point
    L,P,H = q**3*h1,q*q*p,q*h1       # ambient affine lines, planes, hyperplanes
    def fake(b):
        # From W1+W2+W3-3A: chain coefficient for internal ranks S is
        # (-1)^|S| (|S intersect {1,2,3}|-3). For now treat all positive-
        # dimensional affine spaces as spanned, but keep only the b points.
        return (3*(H-1)-2*((h1-1)*b+(h2-1)*L+(h3-1)*P)
                +(h2-1)*b*h1+(h3-1)*(b*p+L*h2))
    def guaranteed_bases(i):
        # A deficient affine i-space has all its retained points in one
        # affine hyperplane, so at least s missing points. Ordered affine
        # bases of these missing points: the next point must avoid the
        # affine span so far, of size at most q**(j-1) at step j+1.
        s = q**i-q**(i-1)
        return s*prod(s-q**j for j in range(i))
    den = [guaranteed_bases(i) for i in (1,2,3)]
    def lower(b):
        d = k-b
        # Every affinely independent (i+1)-tuple determines one i-space.
        counts = [min(cap,prod(max(0,d-j) for j in range(i+1))//den[i-1])
                  for i,cap in zip((1,2,3),(L,P,H))]
        # First remove deficient lines while retaining all higher spaces.
        # Per line with j<=1 points the loss is
        # q*h2 - 2*(h2-1) + (h2-1)*j <= q**3.
        # Next remove deficient planes. Inside such a plane all j<=q
        # retained points are collinear, so it has at most one actual line.
        # Its loss is q*(j+int(j>=2)-2) <= q*(q-1).
        # Finally remove deficient hyperplanes. If the intersection spans
        # an affine plane with n points, l lines and I incidences, the loss
        # is 1-n-l+I <= 1+q*(q+1)*(q-1) <= q**3. In affine dimension
        # 1, 0, or empty it is respectively 1-n, 1, or 3.
        return fake(b)-sum(c*n for c,n in zip((q**3,q*(q-1),q**3),counts)),counts
    # Compute full-projective A,C independently from Gaussian flags and mu.
    fac = [prod((q**j-1)//(q-1) for j in range(1,d+1)) for d in range(6)]
    def W(cuts):
        g = [y-x for x,y in zip(cuts,cuts[1:])]
        return fac[5]//prod(fac[j] for j in g)*q**sum(comb(j,2) for j in g)
    A = W((0,5))
    C = W((0,1,3,5))-W((0,1,5))-W((0,3,5))+A
    threshold = isqrt(4*A*C)
    assert threshold**2 == 4*A*C
    passing = [b for b in range(q**3+1,k+1) if lower(b)[0]>threshold]
    b0 = min(passing)
    assert passing==list(range(b0,k+1))
    print("q, full A,C, threshold",q,A,C,threshold)
    print("B(fake) at full and loss per omitted point",fake(k),fake(k)-fake(k-1))
    print("missing ordered basis denominators",den)
    for b in (b0-1,b0,81 if q==3 else 228):
        bound,counts = lower(b)
        print("b, deficient-space count caps, B lower bound, discriminant lower bound:",
              b,counts,bound,bound**2-4*A*C)
    print("pointwise certified strata (every a, every b>=b0):",
          (h1+1)*(k-b0+1),flush=True)

for q in (3,4):
    affine_bound(q)
```
