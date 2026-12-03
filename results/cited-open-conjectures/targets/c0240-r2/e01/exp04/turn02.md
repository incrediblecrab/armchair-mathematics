```python
from math import comb

# A common conflict is an H=C\D covered by no translate other than C itself.
# M[j] bounds the number of shifts t!=0 with 1 <= |(C+t)\C| <= j.
# This calculation uses only (q,c), not the choice of a particular Singer line.
def bounds(q, c, depth):
    n = q*q + q + 1
    b = n-c
    M = [0]
    for j in range(1, depth+1):
        m = n-1
        for a in (c,b):
            if a > j:
                m = min(m, a*(a-1)//(a-j))
        # For a_t=|(L+t) intersect C|, sum_t a_t(a_t-1)=c(c-1).
        # Each counted shift has a_t >= q+1-j. Remove t=0 first.
        if q > j:
            m = min(m, (c*(c-1)-q*(q+1))//((q+1-j)*(q-j)))
        # For z_t=|(L+t) intersect B|, sum_t (n*z_t-b*(q+1))^2=n*q*b*c.
        # Each counted shift has z_t<=j; t=0 contributes (b*(q+1))^2.
        u = b*(q+1)
        if u > n*j:
            m = min(m, (n*q*b*c-u*u)//(u-n*j)**2)
        assert m >= 0
        M.append(m)
    return M

def evaluate(q,c):
    n = q*q+q+1
    b = n-c
    # h=r+1 translates of L inside C, each pair sharing exactly one point.
    # Cauchy-Schwarz gives h*(q+1)^2 <= c*(q+h).
    h = c*q//(b+q)
    K = min(n*h, b*(2*h-1), n*(n+1)//2)
    if b == 1:
        # Match {x} to C, {x,y} to C\{y}, where B={x}.
        return True
    D = min(c,10)
    M = bounds(q,c,D)
    for j in range(D+1):
        # Protect one point from each nonempty deficit of size <=j.
        # Deficits for D are C\(C+t); their sizes equal |(C+t)\C|.
        f = c-M[j]
        if f < 0:
            continue
        total = 0
        for d in range(min(D,f)+1):
            # Among deletions of size d from f unprotected points, bound the
            # number containing one of the larger deficits by a union bound.
            bad = sum(M[i]*comb(f-i,d-i) for i in range(j+1,d+1))
            total += max(0,comb(f,d)-bad)
            if total >= K:
                return True
    return False

for q in (2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32):
    n = q*q+q+1
    missed = [c for c in range(2*q+1,n) if not evaluate(q,c)]
    print("q =",q," |C| values certified =", n-(2*q+1)-len(missed),
          " unresolved |C| =", missed, flush=True)
```
