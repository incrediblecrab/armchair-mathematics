```python
from fractions import Fraction
from itertools import product

# O indexes the odd residues 2i+1 in Z_(2M). E indexes the evens 2a.
# D consists of all nonzero a for which O avoids i,i+a,i+2a.
# Every a with a,2a in E must belong to D, by the cube (2a,2a,2i+1).
# The cubes (o,o,o) give |E intersect odd indices| <= M-|O|.
def required_D(M, odd, even):
    return max(0, 3*even - 2*(M-odd) - (M-1))

# A box-independent rejection certificate for the proposed area target.
# Write F = complement(O), h=|F|, delta=3h-M. For each a in D the
# hole indicators in every three consecutive positions along +a sum to >=1.
# Their total excess over 1, summed over all starting positions, is delta.
# Check the two pointwise charging inequalities, including overlapping holes.
windows = []
for x,y,z,w in product((0,1), repeat=4):
    if min(x+y+z,y+z+w) < 1:
        continue
    excess = x+y+z-1
    assert x*y+y*z <= excess
    assert x*(1-w) <= excess
    windows.append((x,y,z,w))
print("admissible four-bit windows checked:", len(windows))

# rho(t)=|F \ (F-t)| is half a symmetric-difference size, hence subadditive.
# The two charges give rho(a)>=h-delta/2 and rho(3a)<=delta for each a in D.
# Thus D is disjoint from kS for S={0} union 3D whenever k*delta<h-delta/2.
#
# Kneser's sumset theorem: for K=stabilizer(kS),
# |kS| >= k|S+K|-(k-1)|K|. Since 0 belongs to kS, D misses K, and since
# kS is K-periodic it misses D+K. Multiplication by 3 preserves K and is
# bijective. Therefore |S+K|=|K|+|D+K| and
#              M >= |kS|+|D+K| >= (k+1)|D+K|+|K|.
def upper_D(M, odd):
    h = M-odd
    delta = 3*h-M
    if delta < 0:
        return None, 0
    assert delta > 0  # M is a power of two
    k = (2*h-delta-1)//(2*delta)
    if k < 1:
        return k, M-1
    return k, (M-1)//(k+1)

def rot(x, a, M):
    a %= M
    return ((x >> a) | (x << (M-a))) & ((1<<M)-1)

# Cross-check the computed obstruction against every small odd projection
# in the density range, evaluating each D directly from the cube condition.
for M in (8,16):
    count = 0
    for O in range(1<<M):
        odd = O.bit_count()
        if not M//2 < odd <= 2*M//3:
            continue
        F = ((1<<M)-1)^O
        h, delta = M-odd, 2*M-3*odd
        D = [a for a in range(1,M) if not O & rot(O,a,M) & rot(O,2*a,M)]
        k, upper = upper_D(M,odd)
        assert len(D) <= upper
        for a in D:
            assert 2*(F & ~rot(F,a,M)).bit_count() >= 2*h-delta
            assert (F & ~rot(F,3*a,M)).bit_count() <= delta
        count += 1
    print("M, odd projections cross-checked:", M, count)

# At the requested target h=11M/32, delta=M/32, hence k=10 works at
# every scale. The positive slack below contradicts existence of ANY
# sheared or unsheared box candidate, without enumerating its even boxes.
for n in (6,7,8,9,10,11,12,16,24,40):
    N = 1<<n
    M = N//2
    odd, even = 21*N//64, 19*N//64+1
    k, upper = upper_D(M,odd)
    need = required_D(M,odd,even)
    slack = (k+1)*need+1-M
    assert k == 10 and slack == M//32+45 and upper < need
    print("N, target areas, required |D|, upper |D|, contradiction slack:",
          N, (odd,even), need, upper, slack)

# Find the remaining odd-area range at size 5N/8+1, not just at the
# requested split. Smaller odd areas than shown would require the even
# subgroup itself to beat 5/8; don't assume that is impossible here.
for n in range(8,15):
    N, M = 1<<n, 1<<(n-1)
    remaining = []
    for odd in range(5*M//8+1, 2*M//3+1):
        need = required_D(M,odd,5*N//8+1-odd)
        k, upper = upper_D(M,odd)
        if need <= upper:
            remaining.append(odd)
    print("N, odd areas in the induction window not rejected:",
          N, (min(remaining),max(remaining),len(remaining)) if remaining else None)

# For density s=|O|/M, k works when s>4k/(6k+1).
# The lower bound |D| >= (3/4-s)M+4 contradicts Kneser up to and
# including s=3/4-1/(k+1). The k=10 and k=11 intervals overlap.
intervals = [(Fraction(4*k,6*k+1), Fraction(3,4)-Fraction(1,k+1))
             for k in (10,11)]
assert intervals[0][1] > intervals[1][0] and intervals[1][1] == Fraction(2,3)
print("scale-independent odd-density exclusion intervals (open, closed]:",
      [(str(a),str(b)) for a,b in intervals])
```
