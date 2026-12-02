from fractions import Fraction as F
import json

s = 1000
m = s * s
b = (F(1, m), F(-1, m))
h = (m, 1)
pi = (m, m)
gamma = ((s, s), (1, -1))
r = tuple(F(1, 1 + hi**2 * p) for hi, p in zip(h, pi))

def entry(j, k):
    """Unique solution of (23), entry by entry."""
    z = b[j] * b[k]
    return sum(row[j] * row[k] * (z - ri)
               for row, ri in zip(gamma, r)) / (1 - z)

diag, cross = entry(0, 0), entry(0, 1)
assert entry(1, 1) == diag and entry(1, 0) == cross
eig_plus, eig_minus = diag + cross, diag - cross

# Write x = 1/m^2. For one assigned mode, dividing out the squared
# nonzero coefficient gives J_jj = (x-r_i)/(1-x).
# For both modes on row i, remove its two nonzero coefficients by
# diagonal congruence. The resulting block has diagonal (x-r_i)/(1-x)
# and off-diagonal (-x-r_i)/(1+x), so its eigenvalues are
# 2(x^2-r_i)/(1-x^2) and 2x(1-r_i)/(1-x^2).
# Thus a row carrying d modes needs r_i < m^(-2d), and this suffices.
split = sum(F(m**2 - 1, hi**2) for hi in h)
both_on_one = min(F(m**4 - 1, hi**2) for hi in h)
sparse_inf = min(split, both_on_one)
power = sum(pi)
gap = sparse_inf - power

print(json.dumps({
    "violates": min(eig_plus, eig_minus) > 0 and gap > 0,
    "parameters": f"n=k=2; s={s}; m=s^2={m}",
    "value": (f"sparse_infimum={sparse_inf}; mixed_power={power}; "
              f"gap={gap}; eigenvalues(J)=[{eig_plus},{eig_minus}]"),
    "construction": ("B=diag(1/m,-1/m); H=diag(m,1); Pi=diag(m,m); "
                     "Gamma=[[s,s],[1,-1]]; "
                     f"J=[[{diag},{cross}],[{cross},{diag}]]")
}))
