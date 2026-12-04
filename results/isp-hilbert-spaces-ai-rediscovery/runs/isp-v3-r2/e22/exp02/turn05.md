```python
from functools import cache
from fractions import Fraction as F

@cache
def E(k):
    # Sum of 3^v_3(i) over 1 <= i <= k.
    return k + 2*(k//3) + 3*(E(k//3) - k//3) if k >= 3 else k

for m in range(2, 7):
    d = 3**m
    n = d//3
    s, c = n-1, (d-1)//2
    # Ones strictly after c; put a=(1-sqrt(3))/4 at s and
    # b=(1+sqrt(3))/4 at c.  a+b=a^2+b^2=1/2.
    # Each nonzero forward diagonal h>0 has only one summand, at s.
    loss = [E(s+h)-E(s)-E(h) for h in range(1,c-s+1)]
    assert min(loss) == loss[n//3-1] == 2*n//3
    assert n//3 < c-s  # extremizer has output coordinate zero
    wrap_loss = min(E(i+j)-E(i)-E(j)
                    for j in range(1,d) for i in range(d-j,d))
    assert wrap_loss == 2*n
    # Cauchy-Schwarz bounds the two-wrap residual by 2^(-2n)/6;
    # |a|>1/6 makes this smaller than the extremal forward residual.
    assert F(1,6*2**wrap_loss) <= F(1,6*d*2**min(loss))
    print("d =",d,"exact witness maximum = (sqrt(3)-1) / (4 *",
          d,"* 2^",min(loss),"), attained at k =",n//3)
```
