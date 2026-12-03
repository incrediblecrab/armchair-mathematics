```python
from itertools import combinations
from collections import Counter

# Resolve the five-outlier extension for every surviving two-row geometry.
# In row coordinates the holes have opposite horizontal parity: the two
# full strands partitioning a row are its two order-m cosets. Translation
# and x -> x+c*y let us anchor one hole at 0 independently on each row.
def test_rows(m):
    n = 2*m
    full = (1 << n) - 1
    def rot(z,t):
        return ((z << t) & full) | (z >> (n-t))
    def add(A,B):
        if A.bit_count() + B.bit_count() > n:
            return full
        if A.bit_count() > B.bit_count():
            A,B = B,A
        S = 0
        while A:
            bit = A & -A
            S |= rot(B,bit.bit_length()-1)
            A -= bit
        return S

    # Choosing the other anchor replaces the gap by its negative.
    rows = {}
    for gap in range(1,m+1,2):
        R = [1] + [0]*(n-2)
        for j,x in enumerate(x for x in range(n) if x not in (0,gap)):
            for k in range(j+1,0,-1):
                R[k] |= rot(R[k-1],x)
        assert all(z.bit_count() >= n-2 for z in R[1:-1])
        rows[gap] = R

    counts = Counter()
    for A in rows.values():
        for B in rows.values():
            # F[r][j] contains the horizontal sums using n-r core points
            # with height sum j. At most n-2 points have height 1, so j
            # is literally the number taken there, with no possible alias.
            F = [[0]*n for _ in range(6)]
            for r in range(6):
                L = n-r
                for j in range(max(0,L-n+2),min(n-2,L)+1):
                    F[r][j] = add(A[L-j],B[j])
            assert not (F[0][0] & 1)
            Q = []
            for y in range(2,n):
                missing = full ^ F[1][-y % n]
                while missing:
                    bit = missing & -missing
                    Q.append((-(bit.bit_length()-1) % n,y))
                    missing -= bit
            sig = [1,0,0,0,0,0]
            for r in range(1,min(5,len(Q))+1):
                for P in combinations(Q,r):
                    for j in range(1,r+1):
                        if any((F[j][-sum(y for x,y in T) % n] >>
                                (-sum(x for x,y in T) % n)) & 1
                               for T in combinations(P,j)):
                            break
                    else:
                        sig[r] += 1
            counts[tuple(sig)] += 1
    return counts

total = Counter()
ms = [m for m in range(4,65) if any(m%j==0 for j in range(2,m))]
for m in ms:
    C = test_rows(m)
    total.update(C)
    if m in (4,9,32,63,64):
        print("m =",m,"extension signature -> number of gap pairs:",dict(C),flush=True)
print("composite m tested:",ms)
print("aggregate extension signatures (sizes 0..5):",dict(total))
```
