```python
from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd

# B=8. Let m=M, w=width of row 0, W=largest of the other
# seven widths, and D=#{t : 8t and 16t both belong to A}.
#
# In a counterexample Proposition 2 gives #odds <= floor(8m/3).
# For x=2 mod 4, the triples (x,2x,3x) give
# |row 2|+|row 4|+|row 6| <= 2m by summing their incidences.
# Thus 3w >= m+3, and w+7W >= 5m+1.
#
# For every one of the D steps, B3(8t,8t,z) is forbidden. In
# the W-row its seven memberships reduce exactly to t,2t in
# row 0 and a translate of {0,p,2p} in the window, p=s_r*t.
# The W-row shift drops out because z ranges over the whole row.
def max_safe_width(m, p):
    h = min(p, m-p)
    return min(2*h, m-h)

for m in (2, 4, 8, 16, 32, 64):
    for p in range(m):
        for width in range(m+1):
            feasible = any((z+p) % m < width and (z+2*p) % m < width
                           for z in range(width))
            assert feasible == (width > max_safe_width(m, p))
print("Joint repeated-generator feasibility checked directly through M=64.")

# Odd row slopes are units, so the D values of p are distinct.
# For W>m/2, each has ceil(W/2) <= min(p,m-p) <= m-W.
# Hence if D>0 then 3W <= 2m; since 3 does not divide m,
# 3W <= 2m-1. Counting both signs also gives D <= 2m-3W+2.
#
# In row-0 slope coordinates the selected t form an interval
# of length w. Doubling hits min(w,m/2) distinct even residues;
# the interval contains at least floor(w/2) even residues.
# Their intersection has size >= min(w,m/2)+floor(w/2)-m/2,
# giving a lower bound for D. It is positive under 3w>=m+3
# for even m>=2. W>m/2 follows from w<=m and w+7W>=5m+1.

# Exact Fourier-Motzkin projection of necessary inequalities.
# Rows encode dot((D,W,w,m), coeffs) <= rhs. Infeasibility
# even over the rationals rules out *all* integer parameters.
def eliminate(rows):
    pos = [r for r in rows if r[0] > 0]
    neg = [r for r in rows if r[0] < 0]
    out = {r[1:] for r in rows if r[0] == 0}
    for a in pos:
        for b in neg:
            c = tuple((-b[0])*x + a[0]*y for x,y in zip(a[1:], b[1:]))
            g = 0
            for v in c:
                g = gcd(g, v)
            if g:
                out.add(tuple(v//g for v in c))
    return out

base = {
    (0, 0, 0, -1, -2),  # m >= 2
    (0, 0, 1, -1, 0),   # w <= m
    (0, 0, -3, 1, -3),  # 3w >= m+3
    (0, -7, -1, 5, -1), # w+7W >= 5m+1
    (-1, 0, 0, 0, -1),  # D >= 1
    (0, 3, 0, -2, -1),  # 3W <= 2m-1
    (1, 3, 0, -2, 2),   # D <= 2m-3W+2
}
branches = {
    "w<=M/2": {(0,0,2,-1,0), (-2,0,3,-1,1)},
    "w>M/2":  {(0,0,-2,1,-2), (-2,0,1,0,1)},
}
remaining = set()
for label, extra in branches.items():
    rows = base | extra
    for _ in range(3):
        rows = eliminate(rows)
    lo = max((Fraction(b,a) for a,b in rows if a<0), default=None)
    hi = min((Fraction(b,a) for a,b in rows if a>0), default=None)
    empty = any(a==0 and b<0 for a,b in rows) or (
        lo is not None and hi is not None and lo>hi)
    print(label, "M projection:", "EMPTY" if empty else (lo, hi))
    if not empty:
        assert hi is not None
        m = 2
        while m <= hi:
            if lo is None or m >= lo:
                remaining.add(m)
            m *= 2

for m in sorted(remaining):
    survivors = []
    for w in range(m+1):
        if 3*w < m+3:
            continue
        dmin = min(w, m//2) + w//2 - m//2
        for W in range(m+1):
            if w+7*W < 5*m+1:
                continue
            possible_steps = sum(W <= max_safe_width(m,p) for p in range(m))
            if dmin <= possible_steps:
                survivors.append((w,W,dmin,possible_steps))
    print("M =", m, "surviving integer width pairs:", survivors)
    assert not survivors

# M=1 and a sharpness certificate that lifts to every M:
# each of these five rows is full, the other three are empty.
R = {1,3,4,5,7}
def cube8(x,y,z):
    return {v % 8 for v in (x,y,z,x+y,x+z,y+z,x+y+z)}
edges = [cube8(*g) for g in combinations_with_replacement(range(8),3)]
max8 = max(mask.bit_count() for mask in range(256)
           if not any(all(mask >> v & 1 for v in edge) for edge in edges))
print("M=1 unrestricted maximum:", max8)
print("Sharp rows:", sorted(R), "contained generator triples:",
      sum(edge <= R for edge in edges), "out of", len(edges))
```
