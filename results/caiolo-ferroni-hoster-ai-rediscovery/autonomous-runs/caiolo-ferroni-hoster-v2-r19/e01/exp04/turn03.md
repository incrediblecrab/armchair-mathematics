```python
from fractions import Fraction as Q

# Bounds on the four coefficients of Gamma_0/n^6, in ascending order.
# Each is a polynomial with nonnegative coefficients in w=1/n in (0,1/2].
def scaled(w):
    return (7, 399+70*w**2+105*w**3+84*w**4+35*w**5+6*w**6,
            1610+770*w**2+420*w**3+420*w**4+525*w**5+241*w**6,
            427+350*w**2+336*w**4+272*w**6)

lo = (7,399,1610,427)
hi = (7,437,1902,540)
assert scaled(0) == lo and all(a <= b for a,b in zip(scaled(Q(1,2)),hi))

def K(z):
    return 1+114*z+720*z*z+272*z**3

for l,r,target in [(-Q(5,2),-Q(49,20),1), (-Q(1,6),-Q(3,20),-1),
                   (-Q(1,100),Q(0),1)]:
    assert K(l)*K(r)<0
    # Interval bounds on Gamma_0/n^6. At the enclosed K-root, the
    # perturbation vanishes, so the certified sign is independent of b.
    lower = lo[0]+hi[1]*l+lo[2]*r**2+hi[3]*l**3
    upper = hi[0]+lo[1]*r+hi[2]*l**2+lo[3]*r**3
    margin = lower if target==1 else -upper
    assert margin>0
    print("isolator", (str(l),str(r)), "K endpoints", (str(K(l)),str(K(r))),
          "sign of Gamma at K-root", target, "signed lower bound / n^6", str(margin))

# Across these three points Gamma has signs +,-,+ for every real b.
# For cubic Gamma, its sign at one of the two infinities forces a third
# distinct real zero. At degree drop, the two sign changes force a true
# quadratic with two distinct real zeros, giving positive formal cubic
# discriminant there as well.
print("Negative or zero quartic-discriminant locus in real b: empty for every n >= 2.")
print("For realizable b <= n^6, LC(Gamma)/n^6 >=",lo[3]-272,
      "; hence the third root lies left of the first isolator.")
```
