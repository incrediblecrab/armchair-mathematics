```python
from fractions import Fraction
from functools import lru_cache

# A branch-independent obstruction for the switched-gate search.
# Suppose the selector is parity d and a branch contributes on an affine
# flat X, ALL of whose points survive in the switched spectrum. If m of
# the selected axes are in X, every odd subset of them is a forced image.
# Thus D >= sum r_i^2 for odd m, and D >= sum r_i^2 - min r_i^2 for even m.
#
# The branch's absolute contribution is bounded by (1/2) E|sum r_i e_i|,
# conditional on its selector slice. Adjoin a uniform common sign to the
# axis characters: this preserves the absolute value and yields independent
# signs by affine independence, except possibly for ONE even parity relation
# on p of the m signs, coming from d. Axis sign flips only change its polarity.
# If p != 2, the signs remain pairwise orthogonal on that slice.
#
# For even m we therefore seek Var |sum r_i e_i| >= min r_i^2. Condition
# on all but a small block; after rescaling, the block problem is to prove
# Var |z + sum w_i e_i| >= 1 for arbitrary z and all w_i >= 1.
# Check this EXACTLY, not just at equal weights.

@lru_cache(None)
def clipped_loss(R, C):
    # R and C are unnormalized: u = t / number_of_points.
    # Minimize R*u^2 + sum max(1-C_i*u,0)^2 over u >= 0.
    # Returning 1 for a nonpositive C is a lower bound after clipping at 1.
    if min(C) <= 0:
        return Fraction(1)
    if R == 0:
        return Fraction(0)
    L, H, k = sum(C), R + sum(c*c for c in C), len(C)
    for c in reversed(C):
        if c*L <= H:
            break
        L, H, k = L-c, H-c*c, k-1
    return min(Fraction(1), Fraction(k*H-L*L, H))

def block(p, q, parity):
    # p bits constrained to the indicated parity, q independent bits.
    # Use p=0 for the fully independent block, otherwise p>=3.
    m = p+q
    pts = [x for x in range(1<<m)
           if p == 0 or (x & ((1<<p)-1)).bit_count()%2 == parity]
    N = len(pts)
    bits = [sum(1<<j for j,x in enumerate(pts) if x>>i&1) for i in range(m)]
    assert all(v.bit_count()*2 == N for v in bits)
    assert all((u^v).bit_count()*2 == N
               for i,u in enumerate(bits) for v in bits[:i])

    # The positive set of z + sum w_i e_i is a downset for prefix dominance
    # after sorting weights within the parity group and its complement.
    # Enumerating ALL these downsets safely includes nonthreshold functions.
    prefixes = [((1<<j)-1) for j in range(1,p+1)]
    prefixes += [((1<<j)-1)<<p for j in range(1,q+1)]
    profiles = [tuple((x&v).bit_count() for v in prefixes) for x in pts]
    down = []
    up = [0]*N
    for j,b in enumerate(profiles):
        mask = 0
        for i,a in enumerate(profiles):
            if all(x<=y for x,y in zip(a,b)):
                mask |= 1<<i
                up[i] |= 1<<j
        down.append(mask)

    worst = Fraction(1)
    leaves = 0
    def visit(todo, chosen):
        nonlocal worst, leaves
        if todo:
            j = (todo & -todo).bit_length()-1
            visit(todo & ~up[j], chosen)
            visit(todo & ~down[j], chosen | (todo & down[j]))
            return
        leaves += 1
        # For f = sign(z + sum w_i e_i) and t = E|z + sum w_i e_i|,
        # Var |...| = E(z + sum w_i e_i - t*f)^2. Orthogonally project
        # onto 1,e_1,...,e_m. Drop the constant-term error, use w_i>=1,
        # and retain the FULL squared norm of the orthogonal residual of f.
        c = chosen.bit_count()
        C = tuple(sorted(2*(c-2*(chosen&v).bit_count()) for v in bits))
        R = N*N-(2*c-N)**2-sum(x*x for x in C)
        assert R >= 0
        worst = min(worst, clipped_loss(R,C))
    visit((1<<N)-1,0)
    return worst, leaves

good = []
for p,q in [(0,4),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),
            (5,0),(5,1),(6,0),(7,0)]:
    result = [block(p,q,t) for t in (range(2) if p else range(1))]
    if all(v==1 for v,_ in result):
        good.append((p,q))
    print("local block", (p,q), "clipped exact lower bounds and downset counts:",
          [(str(v),n) for v,n in result], flush=True)

def branch_safe(m,p):
    if m == 0: return True
    if p == 2: return False  # exceptional second moment, deliberately not counted
    if m%2: return True       # second moment equals sum r_i^2
    if m == 2 and not p: return True  # E|r1 e1+r2 e2| = max(r1,r2)
    # Condition on every sign outside the certified block and use total variance.
    # For t=0 this takes only signs outside the original parity constraint.
    return any(t<=p and q<=m-p for t,q in good)

print("Blocks certifying the required unit deficit at both polarities:",good)
for m in range(2,19,2):
    print("axes on a full branch flat:",m,
          "unresolved selector relation sizes (0 = no relation):",
          [p for p in range(0,m+1,2) if not branch_safe(m,p)])
```
