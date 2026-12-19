```python
from decimal import Decimal, localcontext, ROUND_HALF_EVEN
from math import perm
import numpy as np

def scan(limit):
    S = 1 << 32
    with localcontext() as ctx:
        ctx.prec = 55
        logtab = np.array([0] + [
            int((Decimal(i).ln()*S).to_integral_value(rounding=ROUND_HALF_EVEN))
            for i in range(1, 5*limit+5)
        ], dtype=np.int64)
    # Each stored log differs from S*ln(i) by <1, so a signed sum of
    # six table entries has error <6. Products W*S below fit int64.
    assert 8*limit**2*S < 2**62
    counts = [0]*6
    witnesses = []
    highest = (0,)
    for span in range(6, limit+1, 2):
        all_b = np.arange(1, 3*span//2, dtype=np.int64)
        for g in range(3, span-2, 2):
            h = span-g
            b = all_b[g:]
            x = 2*b+1
            A, B = g*(x-g), h*(x+h)
            ok = x*B > (x-2*g)*(A+B)
            # The feasible b form a prefix: (x-2g)(x-g)/(x+h)
            # increases strictly on x>2g.
            nb = np.count_nonzero(ok)
            if not nb:
                continue
            b, x, A, B = b[:nb], x[:nb], A[:nb], B[:nb]
            assert ok[nb-1] and (nb == len(ok) or not ok[nb])
            c = b+h
            counts[0] += nb
            shared = logtab[span]+logtab[x+h-g]
            P = logtab[x]+logtab[h]+logtab[x+h]-logtab[x-2*g]-shared
            Q = logtab[x+2*h]+shared-logtab[x]-logtab[g]-logtab[x-g]
            assert np.all(P+6 > 0) and np.all(Q > 6)

            # Write M=m+1. Each equality has the form
            # T=sum_{u=i+1}^j log((M+u)/(M-u)), W=t_j-t_i.
            # 2z < log((1+z)/(1-z)) < 2z/(1-z^2) for 0<z<1.
            # Consequently W/T < M < W/T + j^2/M.
            # This brackets both ratios independently, without a cap on m.
            base = np.maximum(4098, c+2)
            lo1 = np.maximum(base, (A*S)//(P+6)+1)
            lo2 = np.maximum(base, (B*S)//(Q+6)+1)
            hi1 = np.where(P > 6, (A*S)//np.maximum(P-6,1)+b*b//lo1+1,
                           np.int64(2**62))
            hi2 = (B*S)//(Q-6)+c*c//lo2+1
            lo, hi = np.maximum(lo1,lo2), np.minimum(hi1,hi2)
            ids = np.flatnonzero(lo <= hi)
            counts[1] += len(ids)
            for idx in ids:
                a0, b0, c0 = int(b[idx])-g, int(b[idx]), int(c[idx])
                aa, bb, xx = int(A[idx]), int(B[idx]), int(x[idx])
                low, high = int(lo[idx])-1, int(hi[idx])-1  # back to m
                highest = max(highest, (high,a0,b0,c0))
                def first(m):
                    return xx*bb*perm(m-a0,g) - (xx-2*g)*(aa+bb)*perm(m+b0+1,g)
                if first(low) > 0 or first(high) < 0:
                    continue
                counts[2] += 1
                while low < high:
                    mid = (low+high)//2
                    if first(mid) < 0:
                        low = mid+1
                    else:
                        high = mid
                m = low
                if first(m):
                    continue
                counts[3] += 1
                second = (xx+2*h)*(aa+bb)*perm(m-b0,h) - xx*aa*perm(m+c0+1,h)
                witnesses.append((m,a0,b0,c0,(second>0)-(second<0)))
                if not second:
                    counts[4] += 1
                    print("HIT: n,a,b,c, |centered fourth moment|/D_b =",
                          2*m,a0,b0,c0,2*aa*bb, flush=True)
            counts[5] += 1
        if span in (128,256,512,limit):
            print("span <=",span,
                  "(limit-feasible triples, intersecting integer brackets, first sign crossings,"
                  " integer first roots in intersection, simultaneous hits, gap pairs):",
                  counts, "largest intersecting m endpoint:", highest, flush=True)
    print("first roots in intersection:", witnesses[:40])

scan(1024)
```
