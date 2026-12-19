```python
from fractions import Fraction as F
import numpy as np
from scipy.linalg import eigvalsh

D = 1 << 52

def gap(L, k, s=0, d=0):
    # Compress each cluster of identical leaves to its normalized sum.
    # The discarded eigenvalues are zero; both eigenvalues sought are positive.
    m = L + 1 + 2 * bool(k) + 2*s
    A = np.zeros((m, m))
    def edge(i, j, w=1):
        A[i, j] = A[j, i] = w
    for i in range(L):
        edge(i, i+1)
    j = L+1
    if k:
        for i in (0, L):
            edge(i, j, k**0.5)
            j += 1
    for i in (d, L-d):
        for _ in range(s):
            edge(i, j)
            i, j = j, j+1
    approx = eigvalsh(A, subset_by_index=(m-2, m-1), check_finite=False)

    def above(M):
        # Inertia at the exact rational M/D, on the original tree.
        # All eliminated arms must be positive definite at this threshold.
        assert M > 0
        W = D*D
        u, v = 0, 1
        for _ in range(s):
            u, v = v, M*v-W*u
            assert v > 0
        prev, cur, oldden = 0, 1, 1
        lastsign, changes = 1, 0
        for i in range(L+1):
            if k and i in (0, L):
                den, num = M, M*M-k*W
            elif s and i in (d, L-d):
                den, num = v, M*v-W*u
            else:
                den, num = 1, M
            nxt = num*cur-W*den*oldden*prev
            if nxt:
                sign = 1 if nxt > 0 else -1
                changes += sign != lastsign
                lastsign = sign
            prev, cur, oldden = cur, nxt, den
        return None if cur == 0 else changes

    boxes = []
    for r, value in zip((2, 1), approx):
        center = round(float(value)*D)
        width = 8
        while above(center-width) != r or above(center+width) != r-1:
            width *= 2
            assert width < (1 << 24), (L,k,s,d,r)
        boxes.append((center-width, center+width))
    (blo,bhi),(alo,ahi) = boxes
    assert alo > bhi
    return alo-bhi, ahi-blo  # integer units of 1/D

count = wins = 0
closest = None
for n in range(21, 46):
    comets = {k:gap(n-2*k-1,k) for k in range((n-2)//2+1)}
    ck = min(comets, key=lambda k: comets[k][1])
    cl, ch = comets[ck]
    assert all(ch < a for k,(a,b) in comets.items() if k != ck)
    best = None
    d1 = total_groups = 0
    for s in range(2, (n-8)//2+1):
        for k in range(2, (n-2*s-4)//2+1):
            L = n-1-2*k-2*s
            group = []
            for d in range(1, (L-1)//2+1):
                gl, gh = gap(L,k,s,d)
                count += 1
                wins += gh < cl
                assert gl > ch or gh < cl, ("refinement needed", n,L,k,s,d)
                rec = (F(gl,ch), F(gh,cl), (n,L,k,s,d,ck), (gl,gh,cl,ch))
                if best is None or rec[0] < best[0]:
                    best = rec
                if closest is None or rec[0] < closest[0]:
                    closest = rec
                group.append((gl,gh))
            if group:
                total_groups += 1
                d1 += all(group[0][1] < a for a,b in group[1:])
    if n in (21,25,30,35,40,45):
        print("n,L,k,s,d,comet_k; ratio enclosure in hundredths; d=1 strictly best groups/total:",
              best[2], (int(100*best[0]), -(-100*best[1]//1)), d1, total_groups)
print("count, certified wins against best comet:", count, wins)
print("closest by certified lower ratio: (n,L,k,s,d,comet_k), (g_lo,g_hi,c_lo,c_hi)/2^52:",
      closest[2], closest[3])
```
