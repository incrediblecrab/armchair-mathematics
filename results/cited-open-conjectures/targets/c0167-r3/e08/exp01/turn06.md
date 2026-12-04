```python
from fractions import Fraction as Q
from math import ceil, floor, isqrt
from collections import Counter

# Revisit the two sets of unresolved corner cells from turn 5. Keep their
# original endpoints and depth; test a spectral constraint at the vertex of
# degree b, then a projection bound computed from C itself rather than A.
D = 65536
def down(x):
    x = Q(x)
    return Q(isqrt(x.numerator*D*D // x.denominator), D)
def up(x):
    y = down(x)
    return y if y*y == x else y+Q(1,D)

def inspect(n,m,d,b,a,h):
    k = n-2
    c = Q(2*m,n)
    if n-1 <= 2*a or m >= h*(h+1) or c > h or b < a:
        return None
    h, a = min(h,Q(b)), max(a,c)
    residual = 2*m-d-b
    if not k*d <= residual <= k*b:
        return None
    j,r = divmod(residual,k)
    vmin = Q(d*d+b*b+(k-r)*j*j+r*(j+1)**2,n)-c*c
    lo = max(Q(m)/h-1, down(n-1)-1, (a-1)/2,
             Q(n)*down(d*b)/(d+b)-1)
    rad = k*(2*m*(n-1)-n*a*a)
    if rad < 0:
        return None
    hi = min(h,(-a+up(rad))/(n-1))
    if hi <= lo:
        return None
    vmax = min(h*h-c*c, (b-c)*(c-d),
               (Q(n*n,4)-(c+1-Q(n,2))**2-(lo+1)**2
                -(n-c-2-lo)**2/k)/2)
    if vmax < vmin:
        return None
    rho = Q(d+b)/(d+b+2*down(d*b))
    if n*n*rho <= 4*(c*c+vmin) or Q(n,2)-n*rho*vmax/(2*(c*c+vmax)) >= hi+1:
        return None
    T = 2*m-a*a-lo*lo
    rad = k*T-(a+lo)**2
    if rad < 0:
        return None
    sA = min(up(T),(h+hi+up((k-1)*rad))/k)
    p = min(Q(1),(d-1+d/lo+sA)/(lo+sA))
    if lo*lo >= 4*d*b*p*p:
        return None
    return a,h,lo,hi,sA

def stronger(n,m,d,b,a,h,lo,hi,sA):
    # (LI-A)(A-lambda_n I) is PSD. Its diagonal at a maximum-degree
    # vertex is -L*lambda_n-b. Since lambda_n >= -sA, b <= h*sA.
    if b > h*sA:
        return "maximum-degree spectral constraint"

    # mu=w^T B w=2e(N(v))/d. The star on v and its d neighbours
    # extends to a spanning tree avoiding all e(N(v)) internal edges.
    # Also B+(d/L)ww^T has largest eigenvalue L (Schur at L).
    mu = min(Q(d-1), Q(2*(m-n+1),d), h-d/h)
    alpha = Q(d)/lo
    # Write theta=lambda_1(C). Rank-one monotonicity and its norm bound
    # give L <= theta <= L+d/t-d/L. The other leading eigenvalue is t.
    # tr C=d/t; tr C^2=2(m-d)+2(d/t)w^TBw+(d/t)^2.
    # The n-3 trailing eigenvalues have square sum <= U and sum -z,
    # where z=theta+t-d/t lies between a+lo-alpha and h+hi-d/h.
    k = n-3
    U = 2*(m-d)+2*alpha*mu+alpha*alpha-a*a-lo*lo
    zlo = max(Q(0),a+lo-alpha)  # lower bound for |z|
    zhi = h+hi-d/h              # upper bound for z
    rad = k*U-zlo*zlo
    if rad < 0:
        return "corrected-matrix trace impossible"
    # If one trailing eigenvalue is -s, the other k-1 have sum s-z.
    # Thus (k*s-z)^2 <= (k-1)*(k*sum_of_squares-z^2).
    sC = min(sA, up(U), (zhi+up((k-1)*rad))/k)
    assert sC >= 0
    p = min(Q(1),(mu+alpha+sC)/(lo+sC))
    if lo*lo >= 4*d*b*p*p:
        return "corrected-matrix projection"
    return "unresolved"

for label,low,high,orders,expected in [
    ("small-n arm", Q(57,16), Q(9,2), range(9,11), 708),
    ("large-n corner", Q(1), Q(57,16)+Q(1,256), range(11,18), 996)]:
    counts, left, examples = Counter(), set(), {}
    for n in orders:
        H = min(high,Q(n-1,2))
        for m in range(n-1,ceil(H*(H+1))):
            c = Q(2*m,n)
            for d in range(1,floor(c)+1):
                for b in range(ceil(c),n):
                    todo = [(low,H,0)]
                    while todo:
                        a,h,j = todo.pop()
                        box = inspect(n,m,d,b,a,h)
                        if box is None:
                            continue
                        if j < 9:
                            mid = (a+h)/2
                            todo.extend(((a,mid,j+1),(mid,h,j+1)))
                            continue
                        rule = stronger(n,m,d,b,*box)
                        counts[rule] += 1
                        examples.setdefault(rule,(n,m,d,b,a,h))
                        if rule == "unresolved":
                            left.add((n,m))
    assert sum(counts.values()) == expected
    print(label, "original unresolved cells:", expected, "new dispositions:", dict(counts))
    print("Remaining (n,m) strata:", sorted(left))
    if "corrected-matrix projection" in examples:
        print("Example closed by the new whole-box projection:", examples["corrected-matrix projection"])
```
