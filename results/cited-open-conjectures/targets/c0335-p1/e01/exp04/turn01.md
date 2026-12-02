```python
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 60

def F(q, b, R, a, t):
    # H=qI+2K, where K[u,v] is the depth of the common ancestor.
    # A,B,C are the three H^{-1} products for 1 and the local depth vector.
    leaf = (1/q, 0, 0)

    def attach(s):
        A, B, C = s
        den = 1 + 2*A
        return A/den, (A+B)/den, C+2*B+A-2*(A+B)**2/den

    def node(*groups):
        return tuple(v + sum(k*s[i] for k, s in groups)
                     for i, v in enumerate(leaf))

    # intact[h] includes the edge attaching a regular height-h tree to its parent.
    intact = [attach(leaf)]
    for h in range(1, R):
        intact.append(attach(node((b, intact[-1]))))

    # Only the depth-R leaves are removed, not the cap roots.
    short = intact[R-a-1]
    for d in range(a-1, t, -1):
        short = attach(node((1, short), (b-1, intact[R-d-1])))
    both = attach(node((2, short), (b-2, intact[R-t-1])))
    for d in range(t-1, 0, -1):
        both = attach(node((1, both), (b-1, intact[R-d-1])))
    A, B, C = node((1, both), (b, intact[R-1]))

    # det(qI-D)/det(H), since D=1*d' + d*1' - 2K.
    # On 1-perp, D is negative semidefinite, so sign(F)=sign(q-rho) for q>0.
    return (1-B)**2 - A*C

def bracket(b, R, a, t, n, scale):
    lo, hi = Decimal(0), Decimal(2*R*n)
    for _ in range(110):
        mid = (lo+hi)/2
        if F(mid, b, R, a, t) > 0:
            hi = mid
        else:
            lo = mid
    k = int((lo+hi)*scale/2)
    L, U = Fraction(k, scale), Fraction(k+1, scale)
    assert F(L, b, R, a, t) < 0 < F(U, b, R, a, t)
    return L, U

print("All intervals are open, with endpoint signs checked using exact fractions.")
for R in [4, 5, 6, 8, 10, 12, 16, 20]:
    b, a = 2, R-1
    t = a-2
    n = 1 + (b+1)*(b**R-1)//(b-1) - 2*b**(R-a)
    scale = 10**(len(str(n))+3)
    c, C = bracket(b, R, a, a-1, n, scale)
    u, U = bracket(b, R, a, t, n, scale)
    sep = (C+u)/2 if C < u else (U+c)/2
    fc, ft = F(sep,b,R,a,a-1), F(sep,b,R,a,t)
    print("R", R, "n", n, "rho_C", (str(c), str(C)),
          "gap_T-C", (str(u-C), str(U-c)), "separator", str(sep),
          "signs(C,T)", ((fc>0)-(fc<0), (ft>0)-(ft<0)), flush=True)
```
