```python
import sympy as S

def check(label, lhs, rhs):
    residual = S.expand(lhs - rhs)
    assert residual == 0, (label, residual)
    print(f"{label}: residual = {residual}")

s, t, d, R, c, f = S.symbols("s t d R c f", integer=True)
h, eUU, eUM, eMM, qU, qM = S.symbols("h eUU eUM eMM qU qM", integer=True)
choose2 = lambda x: x * (x - 1) / 2

# eXY counts host row edges; qX sums mask sizes on X.
lU, lM = 2*eUU + eUM, 2*eMM + eUM
vU, vM = t*(d-f) - qU, t*f - qM
E = lU + lM - qU - qM  # sum of d - deg_F(row)
Q = lU + lM + 2*(t-1)*d - 2*(qU+qM)
W = 2*h - t*(t-1) - 2*c
D = choose2(d+1) + h + qU + qM - eUU - eUM - eMM
D0 = choose2(d+t) + c
check("complement edge budget", W-Q, 2*(D-D0))
check("row charge", Q, (t-2)*d + E + vU + vM)

# Fix any t-cover C. All heavy columns (degree > t) belong to C.
# B: sum of heavy degrees; L: sum of light degrees on C; I: edges inside C.
# P: pairs (row, heavy column not masked by that row).
# X = max(R,2t). The last summand is a sum of nonnegative per-column gaps.
B, L, I, P, X = S.symbols("B L I P X", integer=True)
generic_terms = (
    2*(D-D0), E, vU+vM-P, P-B, 2*I, t*X-B-2*L
)
generic_gap = t*X - t*(t-1) - 2*c - (t-2)*d
check("first root bound", sum(generic_terms).subs(h, B+L-I), generic_gap)

# Distinguished maximum column i, R>t. A repair clique of s common
# neighbors has at most s+t-1-R columns. For a J-edge at i it cannot
# use the root: root plus all eligible columns is still fewer than s,
# and the root is adjacent to no row. For a masked row the root is
# not a common neighbor either.
a = R-t+1
check("required row helpers", s-(s+t-1-R), a)
incidence_terms = (2*(eUU-choose2(a)), eUM-a*f)
check("helper incidence debit", lU-a*(a-1)-a*f, sum(incidence_terms))

# g: sum of the OTHER heavy degrees. pU,pM count unmasked incidences
# of those other heavy columns, split by row bank. vU reserves d-f
# distinct slots for i before any slot for another heavy is charged.
g, pU, pM = S.symbols("g pU pM", integer=True)
local_terms = incidence_terms + (
    lM-qM,                  # degree minus mask size on masked rows
    vU-(d-f),               # second copy of remaining U vacancy
    vU-(d-f)-pU, vM-pM,     # vacancies not needed for mandatory columns
    pU+pM-g                 # sum_j (d-f_j-r_j) over other heavies
)
debit = a*(a-1) + (R-1)*f + g
check("distinguished column: full local charge", Q-debit, sum(local_terms))

heavy_terms = (2*(D-D0),) + local_terms + (2*I, (t-1)*X-g-2*L)
heavy_gap = 2*R + (t-1)*X - t*(t-1) - 2*c - a*(a-1) - (R-1)*f
check("second root bound", sum(heavy_terms).subs(h, R+g+L-I), heavy_gap)

# For R >= 2t the cover cap uses X=R. Even discarding (R-1)f,
# the following polynomial must be at least 2c.
cap = S.expand(heavy_gap.subs(X, R) + 2*c + (R-1)*f)
x = S.symbols("x", integer=True, nonnegative=True)
check("all R=2t+2+x", cap.subs(R, 2*t+2+x), -4-(t+4)*x-x**2)
endpoint = heavy_gap.subs(X, R).subs(R, 2*t+1)
check("endpoint with frequency retained", endpoint, t-1-2*c-2*t*f)
print("For c>=1: R>=2t+2 is impossible; R=2t+1 requires 2c+2tf<=t-1.")
print("No upper bound on s or d was used.")
```
