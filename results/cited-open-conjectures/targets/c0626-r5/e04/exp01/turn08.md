```python
from itertools import product
from collections import Counter

# Close the ten-heavy branch. Turn 7 leaves, up to affine normalization
# mod 8, five pairs (0,e1) and (ej,e1-ej), j=2,...,5. The six basis
# labels remain an affine basis at every higher dyadic modulus.
# Normalize them exactly. On lifting from d to q=2d, the four other
# labels become e1-ej+d*h_j, with independent h_j in F2^5.

def forced_lift(q, H, odd, target):
    # Choose the four reverse counts with parity vector exactly 1<<odd.
    # Their high-bit correction is therefore d*H, where H=h_odd.
    # For pair i write a_i-b_i=v_i. Transverse coordinates determine
    # v_1,...,v_4 mod q; length and the first coordinate determine v_0.
    d, cap = q//2, 3*q//4
    mismatch = [((H>>1).bit_count() & 1)] + [(H>>j)&1 for j in range(1,5)]
    for v in product(*[(-d,d) if s else (0,) for s in mismatch]):
        twiceB = target-sum(v)
        if twiceB%2 or twiceB < 0:
            continue
        B = twiceB//2
        if B%q != d*(H&1):
            continue
        reach = 1
        for i,x in enumerate(v):
            lo,hi = max(0,-x), min(cap,cap-x)
            step = 1 if i==0 else 2
            if i:
                lo += (int(i==odd+1)-lo)%2
            nxt = 0
            for b in range(lo,hi+1,step):
                nxt |= reach<<b
            reach = nxt
        if reach>>B&1:
            return True
    return False

for q in (16,32,64):
    by_target = Counter()
    for odd in range(4):
        for H in range(1,32):
            result = tuple(t for t in (q,5*q) if forced_lift(q,H,odd,t))
            by_target[result] += 1
    print("q, single-column parity tests, unresolved:",
          q, sorted(by_target.items()), by_target[()], flush=True)
    assert not by_target[()]
    print("noncanonical assignments excluded / total assignments:",
          32**4-1, "/", 32**4)

# It remains to handle the EXACT antipodal ten-type support modulo 64
# with the other two types completely arbitrary. The ten capacities
# are 63-A_i,63-B_i in the five pairs. The extras have total size D+5,
# where D=sum(A_i+B_i)<=25, since each extra type has capacity <=15.
# For ANY selection of K extras of sum X, the required core length is
# L=320-K. The required differences modulo 64 are
#   v_i=-X_{i+1} (i=1..4), v_0=-K+2X_1-sum_{i=1}^4 v_i.
# A sign choice solves the first coordinate iff sum(v)=L+2X_1 mod 128.
# The shorter signed representative is always possible. If any v_i
# admits both signs, flipping just that sign toggles this congruence.
# Verify local feasibility and exact step-two length intervals, and
# bound their endpoints for all allowed deficits and extra selections.
local = wraps = 0
shortest_max = flip_increase = 0
for A,B in product(range(16), repeat=2):
    if A+B>25:
        continue
    aa,bb = 63-A,63-B
    for r in range(64):
        V = [v for v in range(-bb,aa+1) if v%64==r]
        short = min(V,key=abs)
        assert abs(short)<=32
        shortest_max = max(shortest_max,abs(short))
        if len(V)>1:
            assert len(V)==2 and abs(V[0]-V[1])==64
            flip_increase = max(flip_increase,max(map(abs,V))-abs(short))
        else:
            assert -A <= short <= B
        for v in V:
            lengths = [2*b+v for b in range(bb+1) if 0<=b+v<=aa]
            assert lengths == list(range(abs(v),lengths[-1]+1,2))
            assert lengths[-1] >= 126-abs(v)-2*(A+B)
        local += 1
    # If two representatives and the representative of their sum are
    # in [-A,B], addition in this interval is ordinary integer addition.
    for x,y in product(range(-A,B+1),repeat=2):
        for z in range(-A,B+1):
            if (x+y-z)%64==0:
                assert x+y==z
                wraps += 1

cost = 5*shortest_max+flip_increase
print("local cases, interval additions:",local,wraps)
print("max lower endpoint, min upper endpoint, required L range:",
      cost,630-cost-2*25,(320-30,320-1))
assert cost <= 320-30 and 630-cost-2*25 >= 320-1

# Thus avoidance forces EVERY extra subset to have its five signed
# residues in the box product[-A_i,B_i]. These residues are additive
# mod 64, hence by the checked no-wrap rule also additive as integers
# on subsets. At each coordinate the subset of positive increments
# costs at most B_i, and the negative increments at most A_i. Total
# singleton L1 cost <=D. Each singleton has positive cost: a zero
# increment would require 2*X_1=1 mod 64. There are D+5 singletons.
assert all((2*x-1)%64 for x in range(64))
print("exact antipodal parent: extra singleton cost >= D+5 > D; no lift survives")

# Count covered ordered multiplicities, retaining the two extra formal
# types even if they coincide. Positions of the ten heavy types fixed.
core = Counter({(0,0):1})
for _ in range(10):
    nxt = Counter()
    for (D,o),w in core.items():
        for a in range(min(15,25-D)+1):
            nxt[D+a,o+((63-a)&1)] += w
    core = nxt
covered = Counter()
for (D,o),w in core.items():
    for m in range(16):
        n = D+5-m
        if 0<=n<=15:
            E = o+(m&1)+(n&1)
            covered[(635-E)//2,E] += w
print("ordered multiplicities in final ten-heavy branch by (sum b,sum epsilon):",
      sorted(covered.items()))
```
