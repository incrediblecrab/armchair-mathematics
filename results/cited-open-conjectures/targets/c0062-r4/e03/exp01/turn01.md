```python
import numpy as np
from math import comb

def times_binom(a, s):
    b = np.zeros(len(a) + s, dtype=object)
    b[:len(a)] = a
    b[s:] -= a
    return b

def div_binom(a, s):
    n = len(a)
    assert 0 < s < n
    b = np.zeros(((n + s - 1) // s) * s, dtype=object)
    b[:n] = a
    v = b.reshape(-1, s)
    np.add.accumulate(v, axis=0, out=v)
    assert not np.any(b[n-s:n]), ("inexact division", s, n)
    return b[:n-s].copy()

def ratio(a, num, den):
    for s in num:
        a = times_binom(a, s)
    for s in den:
        a = div_binom(a, s)
    return a

def coeff(a, d):
    return int(a[d]) if 0 <= d < len(a) else 0

def direct(m, k, j, d, B):
    # Extract [x^(m-j)y^j t^d] using Delta_t, independently of the losses.
    M = B
    result = 0
    for i in range(j+1):
        if i == j:
            return result + coeff(M, d)
        e = d - (j-1-i)
        result += coeff(M, e-1) - coeff(M, e)
        M = ratio(M, (k*i+1, k*(m-i)),
                     (k*(m-i-1)+1, k*(i+1)))

def experiment():
    # Each entry tests every size from 2 through the stated upper bound.
    grid = {2:64, 3:56, 4:48, 5:48, 7:40, 8:40, 11:36, 16:36,
            23:30, 32:28, 63:22, 127:18}
    totals = [0, 0, 0]
    for k, last in grid.items():
        B = np.array([1], dtype=object)  # B_1
        counts = [0, 0, 0]
        examples = []
        for m in range(2, last+1):
            prev = B
            B = ratio(prev, (k*(m-1)+1,), (1,))
            j = m//2
            # W_i = [k-1]_t B_(i-1) B_(m-i) C_(m,i)(t^k).
            # C_(m,1) = [m-1]_(t^k).
            W = ratio(prev, (k-1, k*(m-1)), (1, k))
            loss = np.zeros(len(B), dtype=object)
            for i in range(1, j+1):
                assert min(W) >= 0
                offset = (k-1)*(i-1)  # t^(-i) D_i = t^offset W_i
                loss[offset:offset+len(W)] += W
                if i < j:
                    W = ratio(W,
                        (k*(i-1)+1, k*(m-i+1), k*(m-2*i-1)),
                        (k*(m-i-1)+1, k*(i+1), k*(m-2*i+1)))
            margin = B - loss  # index u corresponds to degree d=j+u
            bad = np.flatnonzero(margin < 0)
            if len(bad):
                u = int(bad[0])
                check = direct(m, k, j, j+u, B)
                print("NEGATIVE? m,k,j,d,gain,loss,margin,Delta:",
                      m,k,j,j+u,B[u],loss[u],margin[u],check, flush=True)
                assert check == margin[u]
                return

            first = (k-1)*j
            assert not np.any(margin[:first]) and margin[first] == margin[-1] == 1
            for v in range(min(k, len(margin)-first)):
                if m == 2:
                    expected = int(v <= 1)
                else:
                    expected = comb(m-3+v, v)
                    if m % 2 == 0 and v:
                        expected += comb(m-4+v, v-1)
                assert margin[first+v] == expected, (m,k,v)
            counts[0] += 1
            counts[1] += len(margin)
            counts[2] += int(np.count_nonzero(margin[first:] == 0))
            if m in (last-1,last):
                u = first+k  # first degree not explained by the initial strip
                assert direct(m,k,j,j+u,B) == margin[u]
                examples.append((m, j+u, int(B[u]), int(loss[u]), int(margin[u]),
                                 len(B)-1+j))
        print("k,max_m,pairs,aligned_degrees,holes:", k,last,*counts,flush=True)
        if k in (2,11,127):
            print("  (m,d,gain,loss,margin,last_d):",examples,flush=True)
        totals = [a+b for a,b in zip(totals,counts)]
    print("TOTAL pairs, aligned degrees, holes after onset:", *totals)

experiment()
```
