```python
from itertools import combinations_with_replacement
from math import comb
import numpy as np

def paired_census(s):
    m = s*(4*s+5)
    L, J = m-s, 4*s+1
    ell = L//2
    assert 2*ell == L and 4*ell + 2*s == 2*m
    assert ell-1 >= 2 and 2*s >= 2 and 2*(L-2) >= m-1
    assert 2*m < 63  # Every subset count below fits signed int64.

    # A token is a fixed pair of distinct points of one fibre. Dividing
    # its quotient sum by 2 leaves just its height modulo m.
    base = np.zeros((m+1,m), dtype=np.int64)
    for k in range(2*s+1):
        base[k,0] = comb(2*s,k)

    def extend(dp, y, e):
        out = dp.copy()
        for k in range(1,e+1):
            out[k:] += comb(e,k)*np.roll(dp[:-k], k*y, axis=1)
        return out

    bins = {}
    def record(branch, count, ys):
        assert count > 0, (s, branch, ys)
        if branch not in bins:
            bins[branch] = [0,count,ys,count,ys]
        z = bins[branch]
        z[0] += 1
        if count < z[1]: z[1:3] = [count,ys]
        if count > z[3]: z[3:5] = [count,ys]

    # Translate the fifth height to 0; sort the four interchangeable
    # long heights. Include even projected multisets with no distinct lift.
    for a in range(m):
        A = extend(base,a,ell-1)
        for b in range(a,m):
            B = extend(A,b,ell-1)
            for c in range(b,m):
                C = extend(B,c,ell-1)
                for d in range(c,m):
                    ys = (a,b,c,d)
                    support = set((0,)+ys)
                    if len(support) >= 3:
                        # Trim one token from each of three long fibres.
                        # Any m-token zero sum must use a partial long.
                        count = sum(comb(ell,k)*int(C[m-k,(-k*d)%m])
                                    for k in range(ell+1))
                        record("three trimmed",count,ys)
                    else:
                        # Use m tokens of one height. Include every fifth-
                        # fibre token if using height 0, and none otherwise.
                        count = 0
                        for y in support:
                            avail = ell*ys.count(y)
                            need = m-(2*s if y == 0 else 0)
                            if avail >= need:
                                count += comb(avail,need)
                        record("one height",count,ys)

    assert sum(z[0] for z in bins.values()) == comb(m+3,4)
    print("s,m:",s,m)
    for branch,z in bins.items():
        print(branch, "profiles, min paired witnesses, argmin, max, argmax:", *z)

for s in (1,2):
    paired_census(s)
```
