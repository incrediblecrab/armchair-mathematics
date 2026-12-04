```python
from fractions import Fraction
from itertools import product
from math import lcm
import numpy as np
from scipy.optimize import linprog

# Prove the pivot construction for unbounded q. After reflecting coordinates,
# the more abundant defect is (+1,+1,+1,+1,+1), with multiplicity V >= W.
# X,Y are deficits from q-1 in the aligned and opposing basis capacities.
q, V, W, *rest = np.eye(14, dtype=int)
X, Y, one = rest[:5], rest[5:10], rest[10]
balance = V + W - 5*one - sum(X) - sum(Y)
base = [one, q-9*one, W, V-W, q-one-V, balance, -balance]
for z in X+Y:
    base.extend([z, q-one-z])
base.extend(X[k]-X[0] for k in range(1,5))  # relabel a least X as 0

def certify(premises, target):
    # Floating point only proposes multipliers. Acceptance requires an
    # exact integer identity: den*target = sum_i nums[i]*premises[i].
    A = np.array(premises, dtype=int).T
    lp = linprog(np.ones(A.shape[1]), A_eq=A, b_eq=target,
                 bounds=(0, None), method="highs")
    assert lp.success, lp.message
    weights = [Fraction(float(t)).limit_denominator(10000) for t in lp.x]
    den = lcm(*(w.denominator for w in weights))
    nums = [int(w*den) for w in weights]
    assert min(nums) >= 0
    assert all(sum(n*int(row[k]) for n,row in zip(nums,premises))
               == den*int(target[k]) for k in range(14))
    return den, sum(n != 0 for n in nums)

for switched in (False, True):
    premises = base.copy()
    if not switched:
        i = 0
        premises.extend(q-2*one-X[0]-Y[k] for k in range(1,5))
    else:
        # Relabel any blocked nonpivot coordinate as 1. For integral
        # capacities these cases exhaust the failure of the first pivot.
        i = 1
        premises.append(Y[1]+X[0]+one-q)
    m = X[i]+one
    others = [k for k in range(5) if k != i]
    goals = [V-m, q-5*one-m]
    goals.extend(q-one-Y[k]-m for k in others)

    # Select m defects, q-m aligned terms at i, and m opposing terms
    # at each other coordinate. This sums to zero and uses q+4m terms.
    # Free opposite pairs at k != i: q-1-max(X[k],Y[k]+m).
    # All 16 linear bounds together certify >= 2(q-m) free pairs.
    for mask in product((0,1), repeat=4):
        penalty = sum(X[k] if bit else Y[k]+m for k,bit in zip(others,mask))
        goals.append(4*(q-one)-penalty-2*(q-m))
    certs = [certify(premises, target) for target in goals]
    print("switched:", switched, "exact symbolic certificates:", len(certs),
          "max denominator:", max(d for d,_ in certs),
          "max premises per certificate:", max(n for _,n in certs))

# Verify the sharp family's matching witness as an affine identity in q.
alpha = [q-one]*4+[0*one]
beta = [q-one]*4+[5*one]
A = [4*one, 4*one, q-3*one, q-5*one, 0*one]
B = [q-one, q-one, 2*one, 0*one, 5*one]
s = q-5*one
assert np.array_equal(sum(alpha)+sum(beta)+2*(q-one), 10*q-5*one)
assert np.array_equal(sum(A)+sum(B)+s, 5*q)
for k,sign in enumerate((1,1,-1,-1,-1)):
    assert np.array_equal(A[k]-B[k]+sign*s, -q if k == 4 else 0*q)
for cap,take in zip(alpha+beta+[q-one], A+B+[s]):
    certify([one, q-9*one], take)
    certify([one, q-9*one], cap-take)
print("Sharp family: symbolic 5q-term witness verified with q-5 defects.")
```
