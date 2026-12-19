```python
from fractions import Fraction as F
from math import ceil, floor, isqrt
from collections import Counter

# Independent seam audit, not a reconstruction of the missing forest:
# test an entire closed strip on BOTH sides of L=10.
D = 256
A, H = F(2559,256), F(2561,256)

def sqrt_bounds(q):
    q = F(q)
    k = isqrt(q.numerator*D*D // q.denominator)
    u = F(k,D)
    return u, u if u*u == q else u+F(1,D)

def min_sumsq(k, total):
    a, r = divmod(total, k)
    return (k-r)*a*a+r*(a+1)**2

count = Counter()
left = []
rho = {}
for b in range(ceil(A), ceil(H*(H+1))):
    for d in range(1, floor(H)+1):
        rho[d,b] = F(b+d)/(b+d+2*sqrt_bounds(b*d)[0])

for n in range(floor(2*A)+2, ceil(H*(H+1))+1):
    for m in range(n-1, ceil(H*(H+1))):
        count["all enclosing (n,m) pairs"] += 1
        c = F(2*m,n)
        if c > H:
            continue
        # Trace and Cauchy on the n-2 trailing eigenvalues:
        # (n-1)t <= -L+sqrt((n-2)(2m(n-1)-nL^2)).
        rad = (n-2)*(2*m*(n-1)-n*A*A)
        if rad < 0:
            continue
        hi = min(H, (-A+sqrt_bounds(rad)[1])/(n-1))
        lo = max(F(m)/H-1, sqrt_bounds(n-1)[0]-1, (A-1)/2)
        if hi <= lo:
            continue
        assert lo > 0
        count["(n,m) after trace"] += 1
        # Centered sum-of-squares bound on -lambda_min(A), hence on
        # -lambda_min(C) by interlacing and positive semidefinite update.
        k = n-2
        tail = 2*m-A*A-lo*lo
        rad = k*tail-(A+lo)**2
        if rad < 0:
            continue
        s = min(sqrt_bounds(tail)[1],
                (H+hi+sqrt_bounds((k-1)*rad)[1])/k)
        # Compression's expression (t+1)^2+(n-c-2-t)^2/(n-2)
        # is increasing in t>=0: its derivative is 2*((n-1)t+c)/(n-2).
        Vcap = min(H*H-c*c,
                   (F(n*n,4)-(c+1-F(n,2))**2-(lo+1)**2
                    -(n-c-2-lo)**2/k)/2)
        if Vcap < 0:
            continue
        for d in range(1,floor(c)+1):
            p = min(F(1), (d-1+d/lo+s)/(lo+s))
            for b in range(max(d,ceil(A)), min(n-1,2*m-(n-1)*d)+1):
                count["degree boxes considered"] += 1
                residual = 2*m-d-b
                if residual < k*d or residual > k*b:
                    continue
                Vmin = F(d*d+b*b+min_sumsq(k,residual),n)-c*c
                Vmax = min(Vcap, (b-c)*(c-d))
                if Vmin > Vmax:
                    continue
                # Edgewise AM-GM in ratio form: R >= n*sqrt(db)/(d+b).
                if n*n*d*b >= (hi+1)**2*(d+b)**2:
                    continue
                if lo*lo >= 4*d*b*p*p:
                    count["rejected by projection"] += 1
                    continue
                r = rho[d,b]
                # Either nD <= 2V (then compression suffices), or a direct
                # upper bound on D already gives n/2-D >= hi+1.
                if n*n*r <= 4*(c*c+Vmin):
                    continue
                if F(n,2) - n*r*Vmax/(2*(c*c+Vmax)) >= hi+1:
                    continue
                left.append((n,m,d,b,lo,hi,p))
print("Independent closed seam strip:", A, "<= L <=", H)
print(dict(count))
print("Unrejected parameter boxes (not graphs):", len(left))
if left:
    print("ranges of n,m,delta,b:", [(min(x[i] for x in left),max(x[i] for x in left)) for i in range(4)])
    print("first four (n,m,delta,b,t_lo,t_hi,p_upper):", left[:4])
```
