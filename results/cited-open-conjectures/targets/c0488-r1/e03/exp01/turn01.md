```python
from itertools import product
from math import comb
from collections import Counter, defaultdict

omega = sorted((a for a in product(range(4), repeat=5)
                if sum(a) == 3 and 3 not in a[1:4]), reverse=True)
a = omega[9 - (4 - 1) - 1]
print("paper: omega'_6, H'_6 =", a, sum(a[i]*3**(3-i) for i in range(4)))

# n_i counts ramification coefficients equal to i. This enumerates degree
# profiles for arbitrary D, not just D supported at coordinate sections.
def eigdegrees(t, n):
    return tuple(t - 9*j + sum(n[i]*((i+j)//3) for i in range(3))
                 for j in range(3))

# Bounds on B: no pencil of degree <=5 (such a fiber imposes independent
# conditions on K_B=2H), and no net of degree <=7 (project its plane image).
# Thus h0(8)<=3 by removing a point and h0(11)<=4 by Riemann-Roch.
def cap(d):
    assert d <= 11
    return sum(d >= k for k in (0, 6, 8, 9))

maximum = defaultdict(lambda: -1)
at_five = Counter()
profiles = survivors = weighted = 0
for n2 in range(28):
    for n1 in range(28-n2):
        n = (27-n1-n2, n1, n2)
        for t in range(-18, 12):
            d = 3*t+n1+2*n2
            if not 0 <= d <= 35:
                continue
            b = eigdegrees(t, n)
            assert sum(b) == d-27 and 3*max(b) <= d
            h = tuple(map(cap, b))
            profiles += 1
            weighted += comb(27,n2)*comb(27-n2,n1)
            maximum[d] = max(maximum[d], sum(h))
            if sum(h) == 5:
                at_five[tuple(sorted(h,reverse=True))] += 1
            survivors += sum(h) >= 6
print("arbitrary D: profiles, (deg D, labelled e) pairs, profiles with cap >=6:",
      profiles, weighted, survivors)
print("maximum of sum of caps at each deg A=0,...,35:", [maximum[d] for d in range(36)])
print("cap-five eigenspace patterns and profile counts:", sorted(at_five.items()))

# Exact dimensions (not caps) for D=kH_B and e constant separately on each
# coordinate plane section: each floor correction adds whole hyperplanes.
def hB(k):
    def s(j):
        return comb(3+j, 3) if j >= 0 else 0
    return s(k)-2*s(k-3)+s(k-6)

exact = Counter()
for e in product(range(3), repeat=3):
    for k in range(-2, 2):
        d = 27*k+9*sum(e)
        if 0 <= d <= 35:
            h = tuple(hB(k-j+sum((v+j)//3 for v in e)) for j in range(3))
            exact[d,sum(h)] += 1
print("whole-plane family exact (degree,h0): counts:", sorted(exact.items()))

# For D=H_B, cover all individually labelled choices of weight <=8.
# The j=1 divisor is effective of degree n2<=4, hence has exactly one
# section. The j=2 divisor has negative degree. The j=0 space is H0(H_B).
counts = Counter()
for n2 in range(5):
    for n1 in range(9-2*n2):
        b = eigdegrees(9,(27-n1-n2,n1,n2))
        assert b == (9,n2,-9+n1+n2) and b[2] < 0
        counts[27+n1+2*n2] += comb(27,n2)*comb(27-n2,n1)
print("D=H_B: exact eigenspaces (4,1,0); labelled counts by degree:", sorted(counts.items()))
print("total with exact h0=5 in this last family:", sum(counts.values()))
```
