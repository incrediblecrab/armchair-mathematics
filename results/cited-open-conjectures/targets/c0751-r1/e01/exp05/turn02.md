```python
from itertools import combinations, product
from collections import Counter

def parity_intersection(A, B):
    return len(A & B) % 2

def isolates_pair(i, j, s, sign):
    # u.r_i = sign * 2^s * u.r_j, clearing denominators for negative s.
    R = [(1,0), (0,1), (1,1), (1,-1)]
    a, b = 1 << max(-s, 0), sign * (1 << max(s, 0))
    x, y = (a*R[i][d] - b*R[j][d] for d in range(2))
    dots = [-y*h + x*v for h,v in R]
    assert a*dots[i] == b*dots[j]
    if 0 in dots:
        return False
    odd = [abs(n) // (abs(n) & -abs(n)) for n in dots]
    return odd[i] == odd[j] and len(set(odd)) == 3

for i,j in product(range(4), repeat=2):
    if i == j:
        continue
    threshold = 2 if {i,j} in ({0,1},{2,3}) else 3
    assert all(isolates_pair(i,j,s,sign) for s in range(-40,41)
               if abs(s) >= threshold for sign in (-1,1))

# The projected origin survives. Even generic cardinality means an odd
# total number of asymmetric sites (a site retained on just one sign
# of its line). Thus one orthogonal pair has odd/even asymmetry parities.
#
# For this pair, at |s|>=2 the two choices of sign isolate its two
# possible matchings. XORing their required even collision counts gives
# |{(a,b) in A_i x A_j : b-a=s}| even, where A_i,A_j are asymmetry sets.
# Extreme differences have unique representations when both are nonempty,
# so all differences lie in [-1,1]. If A_j is empty, the same-sign
# matching instead gives that conclusion for A_i and the retained
# symmetric exponent set of j, impossible since the latter has >=7 sites.
# Consequently A_i={t} and A_j={b,c} inside [t-1,t+1].
#
# Orient i so its more populated sign has exponent set F=[0,k) minus
# at most two holes; the other sign has F minus {t}. At n=t+s outside
# [t-1,t+1], the same-sign parity equation determines j's occupancy:
# 1_{F_j+}(n) = 1_F(t+b-n) XOR 1_F(t+c-n).
# For the full interval the RHS has weight 2(c-b)<=4; up to two
# holes change at most four bits. Restoring the three free positions
# gives |F_j+|<=11. Since |F_j+|>=k-3, no k>=15 can work.

def pair_candidates(k):
    B = set(range(k))
    for t in range(k):
        free = {t-1,t,t+1}
        inside = sorted(free & B)
        for h in range(3):
            for holes in combinations(sorted(B-{t}), h):
                F = B-set(holes)
                for b,c in combinations(inside,2):
                    A = {b,c}
                    determined = ({t+b-f for f in F} ^ {t+c-f for f in F}) - free
                    if not determined <= B:
                        continue
                    for mask in range(1 << len(inside)):
                        J = determined | {v for d,v in enumerate(inside) if mask >> d & 1}
                        K = J ^ A
                        if min(len(J),len(K)) >= k-3:
                            yield t, F-{t}, F, J, K

def check(k, state):
    t, I, F, J, K = state
    for s in range(-k,k+1):
        if abs(s)<2:
            continue
        Is = {x+s for x in I}
        Fs = {x+s for x in F}
        assert parity_intersection(Is,J) == parity_intersection(Fs,K)
        assert parity_intersection(Is,K) == parity_intersection(Fs,J)

for k in range(10,15):
    counts = Counter()
    one = None
    for state in pair_candidates(k):
        check(k,state)
        counts[state[0]] += 1
        if one is None:
            B = set(range(k))
            one = [sorted(B-f) for f in state[1:]]
    print("k",k,"normalized orthogonal-pair survivors",sum(counts.values()),
          "by singleton exponent",sorted(counts.items()),"first holes",one,flush=True)
```
