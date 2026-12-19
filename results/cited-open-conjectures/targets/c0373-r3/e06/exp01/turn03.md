```python
from decimal import Decimal, localcontext
from math import isqrt

# Stress the predicted split where it comes closest to an integer from
# either side, so that one row of the pair has an unusually small margin.
with localcontext() as ctx:
    ctx.prec = 110
    slope = (3 + 2*Decimal(2).sqrt()) / ((3 + Decimal(5).sqrt())/2).ln()
    splits = {j: 1 + (1 << j)*slope for j in range(13, 81)}
    frac = lambda j: splits[j] - int(splits[j])
    depths = sorted({13, min(splits, key=frac), max(splits, key=frac), 80})

def up(a, b):
    return -(-a // b)

def normalized(n, k, D):
    m = n-k
    assert 0 < m <= k
    lo = hi = tl = th = D
    h = 0
    while h < m:
        p = (2*k+2*h)*(2*k+2*h+1)*(m-h)
        q = (h+1)*(2*k+h)*(k+h+1)**2
        tl, th = tl*p//q, up(th*p, q)
        h += 1
        if h % 2:
            lo, hi = lo-th, hi-tl
            if th <= 2:
                # The remaining alternating tail lies in [0,th/D]:
                # successive absolute terms have ratio <= 2/(h+1).
                hi += th
                break
        else:
            lo, hi = lo+tl, hi+th
    assert 0 < lo <= hi
    return lo, hi

def check(n, J):
    D = 1 << ((J+1)*(J+2)//2 + 10*J + 220)
    rlo = (3*D + isqrt(5*D*D))//2
    center = 2*n - (isqrt(8*n*n)+1)//2
    left, right = center-5, center+5
    base = left-(J+1)
    end = right+(J+1)
    s = [normalized(n,k,D) for k in range(base-1,end+2)]
    a = []
    for i,k in enumerate(range(base,end+1),1):
        m = n-k
        p, q = D*(k+1)**2*(m+1), k*k*m
        a.append((p*s[i][0]**2//(q*s[i-1][1]*s[i+1][1]),
                  up(p*s[i][1]**2, q*s[i-1][0]*s[i+1][0])))

    for j in range(J+2):
        for t,(l,u) in enumerate(a):
            if l <= D:
                raise ArithmeticError(("rho not certified >1", n, base+t, j))
        if j >= J:
            targets = range(left-base,right-base+1)
            i = min(targets,key=lambda t:a[t][0])
            l,u = a[i]
            assert all(i == t or u < a[t][0] for t in targets)
            below = []
            for t in targets:
                if a[t][1] <= rlo:
                    below.append(base+t)
                else:
                    assert a[t][0] > rlo
            M = 10**12*l//D
            assert M == 10**12*u//D
            print("n", n, "depth", j, "window", (left,right),
                  "unique_argmin", base+i, "floor(1e12*min_rho)", M,
                  "below_R_count", len(below), flush=True)
            if j == J:
                # This resolves the side of R even when the ordinary
                # 12-decimal floors of min_rho and R are identical.
                g = 10**9*n*(l-rlo-1)//D
                assert g == 10**9*n*(u-rlo)//D
                print("  floor(1e9*n*(min_rho-R))", g, flush=True)
            if not below or j == J+1:
                return

        b = []
        for i in range(1,len(a)-1):
            l,u = a[i]
            vl,vu = a[i-1]
            wl,wu = a[i+1]
            b.append(((l-D)**2*vu*wu//(D*(vu-D)*(wu-D)),
                      up((u-D)**2*vl*wl, D*(vl-D)*(wl-D))))
        a,base = b,base+1

for J in depths:
    n = int(splits[J])
    print("predicted depth", J, "row pair", (n,n+1), flush=True)
    check(n,J)
    check(n+1,J)
```
