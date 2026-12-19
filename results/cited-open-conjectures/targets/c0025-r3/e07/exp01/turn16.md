```python
from fractions import Fraction as F
from itertools import product

# Enumerate possible EXACT totals of pi's zero columns at 7-divisible
# orders. No assumption about which candidate fusion system Fi24' has.
# P is the order-343 Heisenberg group, Z its center, Q=P/Z. Take the
# two point-stabilizing directions in Q as the axes (turn 14).
# A, the N_G(P)-image on Q, interchanges the axes. It contains an
# order-3 diagonal fixing the first axis pointwise: lift the 7-cycle
# automizer in A7 on Fix(U). Conjugating by an axis swap gives the
# other independent diagonal. Thus C3 x C3 <= A <= GL1(7) wr S2.

def mul(x, y, mod):
    s,i,j = x
    t,k,l = y
    if s:
        k,l = l,k
    return (s^t, (i+k)%mod, (j+l)%mod)

small = list(product(range(2),repeat=3))
full = list(product(range(2),range(6),range(6)))
# An element is diag(3^i,3^j) times the axis swap to the power s.
def action(g, L):
    s,i,j = g
    x,y = (0,1) if L == 7 else (1,L)
    if s:
        x,y = y,x
    x,y = x*pow(3,i,7)%7, y*pow(3,j,7)%7
    return (7,y) if not x else (y*pow(x,-1,7)%7,x)

def det(g):
    s,i,j = g
    return (-1)**s*pow(3,i+j,7)%7

def ordinary_sector(a,c):
    # For X not conjugate to Z, C_G(X)/X has cyclic Sylow of order
    # 7 with automizer c. Its 7'-fraction is 1-6/(7c): centralizers
    # of nonidentity Sylow elements there have normal 7-complements.
    return F(6,7*a)*(1-F(6,7*c))

totals = set()
survivors = []
for mask in range(1,256,2):
    H = {x for i,x in enumerate(small) if mask>>i & 1}
    if not any(x[0] for x in H) or any(mul(x,y,2) not in H for x in H for y in H):
        continue
    A = [g for g in full if tuple(v%2 for v in g) in H]
    az = len({det(g) for g in A})
    b = len(A)//az
    assert 48%b == 0
    zsector = F(6,7*az)*(1-F(48,49*b))  # turn 12
    all7 = zero7 = zsector
    optional = []
    remaining = set(range(8))
    while remaining:
        L = min(remaining)
        orbit = {action(g,L)[0] for g in A}
        remaining -= orbit
        st = [g for g in A if action(g,L)[0]==L]
        diagonal = {(action(g,L)[1],det(g)) for g in st}
        assert len(diagonal)==len(st)
        a = len({t for t,d in diagonal})
        c = len(diagonal)//a

        # The preimage E of L has seven complements X to Z, all
        # P-conjugate. If X is not conjugate to Z then E is Sylow in
        # C_G(X) and Z is its unique central-type line. Consequently
        # fusion of such X is exactly by the A-orbits on directions:
        # adjust a conjugator first to carry E to E', then P to P.
        # On (E/Z,Z) the diagonal actions are exactly the pairs above
        # (Sylow conjugacy in the kernel of the diagonal map). An
        # inner shear restores X without altering either scalar.
        # Hence a is its automizer, c is the automizer in C_G(X)/X.
        sector = ordinary_sector(a,c)
        if L==0:
            assert orbit=={0,7} and c in (3,6)
            all7 += sector
            zero7 += F(6,7*a)*({3:F(1,9),6:F(11,36)}[c])
        else:
            # If X IS conjugate to Z, E also lies in a Sylow with
            # center X. The two Sylows induce the two transvection
            # groups generating SL2(7) on E. Its diagonal elements
            # require (t,t^-1) on (E/Z,Z) for every nonzero t.
            eligible = all((t,pow(t,-1,7)) in diagonal for t in range(1,7))
            if eligible:
                optional.append(sector)  # either ordinary, or counted in zsector
            else:
                all7 += sector
                zero7 += sector
    for use in product((0,1), repeat=len(optional)):
        extra = sum(u*m for u,m in zip(use,optional))
        total, zeros = all7+extra, zero7+extra
        # Frobenius divisibility: the number of roots of x^|G|_{7'}=1
        # is a multiple of |G|_{7'}, so 343 times the 7'-mass is integral.
        if (343*(1-total)).denominator != 1:
            continue
        assert 0 < zeros <= total < 1
        totals.add(zeros)
        survivors.append((zeros, len(A), az, b, total))
assert totals
gap, known = F(118669,933075), F(5474,37323)
print("possible exact 7-divisible zero masses:", sorted(totals))
print("minimizing cases (zeros, |A|, a_Z, b, all 7-singular):",
      sorted(set(s for s in survivors if s[0]==min(totals))))
print("remaining mass >=", min(totals), "versus threshold", gap)
print("delta >=", known+min(totals), "excess >=", min(totals)-gap)
assert min(totals)>gap
```
