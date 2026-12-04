```python
from fractions import Fraction as Q
from math import isqrt

# Compress the exclusion into three rational certificates, without an LP.
# p = a + L. Bridge endpoint charges are b(1)=B-p, b(d)=p*(1-2/d).
# In a nontrivial component of order s after bridge deletion, a vertex
# with k nonbridge neighbors charges each such edge at its end by
# b(d) - L + 2*L*(1-1/s)/k. The degree-two deletion test gives d>=3.
#
# Since k<=min(d,s-1), the endpoint charge is bounded below by
# a*(1-2/d) + 2*L*[ (1-1/s)/min(d,s-1) - 1/d ].
# For endpoints i<=j, the sum is minimized at s=j+1: its variable
# part is decreasing up to i+1, decreasing from i+1 to j+1 (the
# coefficient of 1/s there is positive), then increasing thereafter.

def covers(i, j, charge):
    # charge >= (1/sqrt(i)-1/sqrt(j))**2, by exact sign-aware squaring
    z = Q(1, i) + Q(1, j) - charge
    return z <= 0 or z*z <= Q(4, i*j)

for lo, D, a, p, B in [
    (24, 48,  Q(3,20), Q(1,3),  Q(3,4)),
    (49, 72,  Q(1,6),  Q(3,8),  Q(4,5)),
    (73, 230, Q(1,5),  Q(5,12), Q(9,10)),
]:
    L = p-a
    b = [None, B-p] + [p*(1-Q(2,d)) for d in range(2,D+1)]
    bridges = nonbridges = 0
    for i in range(1,D+1):
        for j in range(i,D+1):
            assert covers(i, j, b[i]+b[j]), ("bridge",i,j)
            bridges += 1
            if i >= 3:
                u = Q(1,i) + Q(1,j)
                lower = 2*a*(1-u) - 2*L*u/(j+1)
                assert covers(i, j, lower), ("nonbridge",i,j)
                nonbridges += 1

    # Summed vertex charges equal 2*a*(c-1)+B*t-2*L:
    # each nontrivial component contributes a mark 2/s-(d-k) at
    # each vertex; singleton marks are 2-d. All marks sum to 2
    # because the bridge contraction is a tree.
    t = isqrt(4*D-1)
    h = max(41,lo-2)
    U = lambda c: 2*a*(c-1)+B*t-2*L
    assert all(U(c)<h for c in range(81,101))
    print(f"Delta {lo}..{D}: {bridges} bridge and {nonbridges} nonbridge "
          f"degree pairs certified; t<={t}, h>={h}, "
          f"F81<={U(81)}, F100<={U(100)}, guaranteed h-F>={h-U(100)}")
```
