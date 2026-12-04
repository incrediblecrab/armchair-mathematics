```python
import sys, time, math
from pathlib import Path
from fractions import Fraction

work = Path("/tmp/lis-cutoff-5pufaz0a")
sys.path.insert(0, str(work))
import driver as eng

widths = {1024: list(range(51, 65)), 2048: list(range(76, 92))}
keys = [(n, j) for n, js in widths.items() for j in js]
# Widths outside a center band can supply neighbors, but are not tested as centers.
centers = {1024: list(range(59, 64)), 2048: list(range(77, 91))}
assert set(range(52, 59)) <= set(eng.centers(32))

def median_scan(seconds):
    deadline = time.monotonic() + seconds
    Q, med = [], {}
    for a in range(min(j for n, j in keys)):
        remaining = deadline - time.monotonic()
        if remaining < 2:
            print("Resume with the same keys; next tail index:", a, flush=True)
            return
        tail = eng.solve(keys, a, remaining - 1)
        if tail is None:
            print("Partial CRT saved at tail index:", a, flush=True)
            return
        Q.append(tail)  # Q[a][n,j] counts j-lambda_2 >= a, not > a.
        if a == 0:
            assert all(0 < tail[n,j] <= math.factorial(n) for n,j in keys)
            for n, ks in centers.items():
                scores = []
                for k in ks:
                    l,c,r = (tail[n,j] for j in (k-1,k,k+1))
                    D = c*c-l*r
                    scores.append((Fraction(D,c*c), k))
                    if D <= 0:
                        print("NONPOSITIVE ACTUAL GAP", n,k, *(hex(x) for x in (l,c,r,D)), flush=True)
                v,k = min(scores)
                print("actual gaps",n,len(ks),"positive",sum(x>0 for x,_ in scores),
                      "minimum at",k,"floor(10^24 D/P_k^2)",10**24*v.numerator//v.denominator,flush=True)
            continue
        assert all(0 <= tail[key] <= Q[a-1][key] for key in keys)
        for key in keys:
            if key not in med and 2*tail[key] <= Q[0][key]:
                assert 2*Q[a-1][key] > Q[0][key]
                med[key] = a-1
                if 2*tail[key] == Q[0][key]:
                    print("exact half-mass tie:", key, a-1, flush=True)
        print("gap cutoff",a-1,"medians bracketed",len(med),"/",len(keys),flush=True)
        if len(med) == len(keys):
            break
    if len(med) != len(keys):
        raise ArithmeticError("Median was not bracketed by the computed tails")
    S = 10**18
    for n, js in widths.items():
        print("n, first width, consecutive lower gap medians:", n, js[0], [med[n,j] for j in js])
        print("k,d,does_majority_switch, floor(10^18 times [D_A,D_B,X,D]/P_k^2), floor(10^18 X/(D_A+D_B))")
        for k in centers[n]:
            jj = (k-1,k,k+1)
            lo,hi = min(med[n,j] for j in jj),max(med[n,j] for j in jj)
            if lo == hi:
                continue
            l,c,r = (Q[0][n,j] for j in jj)
            D = c*c-l*r
            for d in range(lo,hi+1):
                al,ac,ar = (Q[d+1][n,j] for j in jj)
                bl,bc,br = l-al,c-ac,r-ar
                DA,DB = ac*ac-al*ar,bc*bc-bl*br
                X = 2*ac*bc-al*br-bl*ar
                W = DA+DB
                assert W+X == D
                print(k,d,d<hi,[S*x//(c*c) for x in (DA,DB,X,D)],S*X//W if W else None)
    print("median scan complete",flush=True)

median_scan(262)
```
