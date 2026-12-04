```python
from itertools import product, combinations
from math import factorial, isqrt, lcm
from collections import Counter

# n=4. Exhaust the vertices of a preparation octahedron; do not discretize
# either receiver's decoder. Antipodal representatives have first sign +1.
S = [(1,) + s for s in product((-1, 1), repeat=3)]
R = []
stats = Counter()
misses = []
one_bob_strict = 0

# V[j] = 8*d_j. For p_j = q_j / sum(q), certify
# D = sum_j V[j] V[j]^T / p_j <= 144 I, tr(D) <= 288.
# 144 = (8 beta_4)^2. Zero rows may have zero probability.
def cert(V, q):
    if any(w == 0 and any(v) for v, w in zip(V, q)):
        return False
    Q = sum(q)
    if not Q:
        return not any(any(v) for v in V)
    den = lcm(*(w for w in q if w))
    F = [[sum(Q*(den//w)*v[a]*v[b] for v,w in zip(V,q) if w)
          for b in range(3)] for a in range(3)]
    if sum(F[i][i] for i in range(3)) > 288*den:
        return False
    A = [[144*den*(i == j)-F[i][j] for j in range(3)] for i in range(3)]
    if min(A[i][i] for i in range(3)) < 0:
        return False
    if any(A[i][i]*A[j][j] < A[i][j]**2 for i,j in combinations(range(3),2)):
        return False
    a,b,c = A[0]
    _,d,e = A[1]
    f = A[2][2]
    return a*d*f+2*b*c*e-a*e*e-d*c*c-f*b*b >= 0

# Why this certifies the prescribed 8x8 pencil at t=1/2 for ALL output axes:
# for any unit w, let T_i map an input direction u to the three correlations
# <(u.sigma)^T tensor sigma_b^(i)>_w. For orthonormal u,v, the observables
# optimizing |T_1 u| and |T_2 v| anticommute and square to I, so their
# squared expectations sum to <=1. Exchanging receivers gives the other pair.
# Thus C=(T_1^T T_1+T_2^T T_2)/2 has its top two eigenvalues summing to <=1.
# Weighted Cauchy gives [sum_j sqrt(V[j]^T C V[j])]^2 <= tr(C D) <= 144.
# This bounds the Rayleigh quotient of (H_1+H_2)/2 by 12/8 = beta_4.

def test(k):
    global one_bob_strict
    V = [[sum(S[h][j]*sg for h,(axis,sg) in enumerate(R) if axis == a)
          for a in range(3)] for j in range(4)]
    mult = 2**k * factorial(3)//factorial(3-k)
    norms = [sum(x*x for x in v) for v in V]
    # A certified lower bound, used only to count nontrivial tests:
    # the identity channel to Bob 1 alone can attain sum_j |V[j]| / 8.
    if sum(isqrt(10**12*x) for x in norms) > 12*10**6:
        one_bob_strict += mult
    weights = [
        ("uniform", [int(bool(x)) for x in norms]),
        ("coordinate", [abs(v[0]) for v in V]),
        ("coordinate", [abs(v[1]) for v in V]),
        ("coordinate", [abs(v[2]) for v in V]),
        ("length", [isqrt(x*256**2) for x in norms]),
        ("l1", [sum(map(abs,v)) for v in V]),
    ]
    for name,q in weights:
        if cert(V,q):
            stats[name] += mult
            return
    stats["unresolved"] += mult
    if len(misses) < 5:
        misses.append((R.copy(),V))

def generate(k):
    if len(R) == 8:
        test(k)
        return
    # Quotient only by a simultaneous signed permutation of input axes.
    for a in range(k):
        for sg in (-1,1):
            R.append((a,sg))
            generate(k)
            R.pop()
    if k < 3:
        R.append((k,1))
        generate(k+1)
        R.pop()

generate(0)
assert sum(stats.values()) == 6**8
print("Labelled vertex templates by exact pencil certificate:", sorted(stats.items()))
print("Templates certified capable of strict *single*-receiver advantage:", one_bob_strict)
print("First unresolved templates (not witnesses):", misses)
```
