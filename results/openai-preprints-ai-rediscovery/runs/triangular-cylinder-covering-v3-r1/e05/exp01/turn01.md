```python
from fractions import Fraction as F
from itertools import combinations
from math import sqrt

# Coordinates: slice lengths 1+t, 1-t. Costs and savings are divided by sqrt(2).
# A rectangle is (x_center_at_zero, x_velocity, width, y_center_at_zero, y_velocity, height).
def exact_saving(rects):
    axes = []
    cuts = {F(-1), F(0), F(1)}
    for j, sign in [(0, 1), (3, -1)]:
        intervals = [((F(-1,2), F(-sign,2)), (F(1,2), F(sign,2)))]
        for R in rects:
            a, v, w = R[j:j+3]
            intervals.append(((a-w/2, v), (a+w/2, v)))
        axes.append(intervals)
        for (a,b), (c,d) in combinations(sum((list(I) for I in intervals), []), 2):
            if b != d:
                t = (c-a)/(b-d)
                if -1 < t < 1:
                    cuts.add(t)

    def candidates(t):
        lens = []
        for axis in axes:
            I = [(a+b*t, c+d*t) for ((a,b),(c,d)) in axis]
            def meet(ids):
                return max(F(0), min(I[i][1] for i in ids)-max(I[i][0] for i in ids))
            a,b,k = meet([0,1]),meet([0,2]),meet([0,1,2])
            lens.append((a,b,k,a+b-k))
        (a,b,k,u),(c,d,l,v) = lens
        M = 1+abs(t)
        return [F(0),a+c-M,b+d-M,u+l-M,k+v-M]

    def integrate(ids):
        total = F(0)
        points = sorted(cuts)
        for left,right in zip(points,points[1:]):
            A, B = candidates(left), candidates(right)
            roots = {F(0), F(1)}
            for i,j in combinations(ids,2):
                e,f = A[i]-A[j], B[i]-B[j]
                if e*f < 0:
                    roots.add(e/(e-f))
            roots = sorted(roots)
            def value(r):
                return max(A[i]+r*(B[i]-A[i]) for i in ids)
            total += (right-left)*sum((v-u)*(value(u)+value(v))/2
                                      for u,v in zip(roots,roots[1:]))
        return total
    return tuple(integrate(ids) for ids in ([0,1],[0,2],range(5)))

def price_sq(R):
    _,p,w,_,q,h = R
    return (w*h)**2/(F(1,2)+p*p+q*q)

# Whole-price comparison without floating-point radicals.
def exceeds(D, sq1, sq2):
    k = D*D-sq1-sq2
    return D > 0 and k > 0 and k*k > 4*sq1*sq2

# Two individually useless rectangles cooperate to span the long coordinate.
# Short velocities differ by 1/n. Each long outer endpoint tracks the slice.
# The crossing time T balances the short-coordinate sweep and the maximum height.
for n in [4,8,16,32,64,128]:
    w = F(1,n)
    p = F(n)
    T = 1/(p+F(1,2))
    h = (1+T)/2
    R = (F(1,2),p,w,(h-1)/2,F(1,2),h)
    S = (F(1,2),p+w,w,(1-h)/2,F(-1,2),h)
    D1,D2,D = exact_saving([R,S])
    a,b = price_sq(R),price_sq(S)
    print("n",n,"singles",D1,D2,"D",D,"beats both prices",exceeds(D,a,b),
          "D/C",round(float(D)/(sqrt(a)+sqrt(b)),9))
```
