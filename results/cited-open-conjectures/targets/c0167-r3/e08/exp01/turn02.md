```python
from fractions import Fraction as F
from hashlib import sha256
from math import ceil, isqrt
from pathlib import Path
import sympy as sp

# Check only filenames keyed by the requested digest; do not enumerate shared storage.
digest = "92096c71770b820ba8c8556ebe22159595b74fe740e16612cc1485c1ad31eb6e"
found = []
for ext in ("", ".bin", ".forest", ".json", ".jsonl", ".gz", ".zip"):
    p = Path(digest + ext)
    if not p.is_symlink() and p.is_file():
        with p.open("rb") as f:
            h = sha256()
            for chunk in iter(lambda: f.read(65536), b""):
                h.update(chunk)
        found.append((p.name, h.hexdigest() == digest))
print("Digest-named artifacts (name, raw SHA match):", found)

# Count the exact integer (n,m) projection of the high-range root domain.
# At fixed n, u=min(1800,(n-1)/2). The possible m run from n-1 to
# ceil(u(u+1))-1: strictness permits approaching an excluded u from below.
# For n>=3602, u=1800 is attained, and the counts form a triangular sum.
def count_at_sup(n, u):
    return max(0, ceil(u*(u+1)) - (n-1))

head = sum(count_at_sup(n, F(n-1, 2)) for n in range(22, 3602))
N = 1800*1801
k = N-3602+1
tail = k*(k+1)//2
assert count_at_sup(3601, F(1800)) == k+1
assert count_at_sup(3602, F(1800)) == k
assert count_at_sup(N, F(1800)) == 1
print("10<=L<=1800: distinct (n,m) strata:", head+tail,
      "; n=22..3601:", head, "; n=3602..3241800:", tail)

# Derive an independent whole-box projection bound for comparison with
# forest leaves, not an assumption about what rule the missing forest uses.
t, x, z, m, L = sp.symbols("t x z m L", positive=True)
assert sp.expand(t*(x-z/t)**2 - z**2/t - (t*x**2-2*x*z)) == 0
assert sp.expand(2*m-L**2-t**2+(L-t)**2 - (2*m-2*L*t)) == 0
# First identity with z=sqrt(delta)*w^T y gives the Schur congruence
# tI-A ~ diag(t,tI-C). Thus C has one eigenvalue >t and at least one =t.
# Second identity bounds sum_{i>=3} lambda_i(A)^2 by 2L in a violation.
# Hence C >= B >= -sI in quadratic form whenever s>=sqrt(2L).
# For p=||Pw||^2, w^T Cw >= t*p-s*(1-p). Also w^T Bw is the
# average internal degree in N(v), at most delta-1.
def upper_sqrt(q, D=256):
    k = isqrt((q.numerator*D*D)//q.denominator)
    u = F(k, D)
    if u*u < q:
        u += F(1, D)
    assert (u-F(1, D))**2 < q <= u*u
    return u

def projection_upper(L_hi, t_lo, delta_hi):
    assert t_lo > 0 and delta_hi >= 1
    s = upper_sqrt(2*L_hi)
    # Choose the SAME certified s on both sides of the rearranged inequality
    # (t_lo+s)*p <= delta_hi-1+delta_hi/t_lo+s. No ratio monotonicity needed.
    return s, min(F(1), (delta_hi-1+F(delta_hi)/t_lo+s)/(t_lo+s))

# Independent test box crossing the L=10 seam; not a claimed forest leaf.
s, p = projection_upper(F(41, 4), F(9), 2)
rhs = 4*2*20*p*p
assert rhs < 9**2 <= 4*2*20
print("Throughout 39/4<=L<=41/4, 9<=t<=10, delta<=2, b<=20:",
      "s =", s, "; ||Pw||^2 <=", p, "; 4*delta*b*||Pw||^4 <=", rhs,
      "< 81 <= t^2. The unprojected bound alone does not reject this box.")
```
