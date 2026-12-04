```python
from collections import Counter
from math import comb, gcd
import sympy as sp

# Seek a dimension-independent certificate for the same two-box family.
# Atom P=t^j(1+t)^l for a factor with s coordinates.
# Invariants: deg(P)<=s and delta=2*j+l-s belongs to {-1,0,1}.
t, J, l = sp.symbols("t J l", nonnegative=True)
for delta in (-1, 0, 1):
    j = J + max(0, delta)  # exactly the condition j+l <= s, with j>=0
    s = 2*j + l - delta
    for e in (0, 1):
        # Multiplying the sequence by r+e changes its numerator by T_e.
        lhs = e + j + (s+1-e-j)*t + l*t*(1-t)/(1+t)  # T_e(P)/P
        A, B = j+e, s+1-e-j-l
        excess = int(sp.expand(B-A))
        common = sp.expand(A + min(0, excess))
        rhs = 2*l*t/(1+t) + common*(1+t) + max(0,-excess) + max(0,excess)*t
        assert sp.cancel(lhs-rhs) == 0
        assert all(v >= 0 for v in sp.Poly(common, J).all_coeffs())
        offsets = {delta}  # both central terms have new delta equal to old delta
        if excess < 0:
            offsets.add(delta-1)  # unchanged atom
        if excess > 0:
            offsets.add(delta+1)  # t times old atom
        assert offsets <= {-1, 0, 1}
        print("delta,e:", delta,e, "common:",common, "B-A:",excess,
              "permitted child offsets:",sorted(offsets))

# Independently expand the certified atoms and compare coefficient-by-coefficient
# with the Ehrhart numerator computed directly from r^k(r+1)^(s-k).
N = 64
atoms = {(0,0): {(0,0): 1}}
checked = 0
for s in range(N+1):
    for k in range(s+1):
        if s:
            e = int(k == 0)
            child = Counter()
            for (j,h), w in atoms[s-1,max(0,k-1)].items():
                A, B = j+e, s-e-j-h
                for jj, hh, c in ((j+1,h-1,2*h), (j,h+1,min(A,B)),
                                  (j,h,max(0,A-B)), (j+1,h,max(0,B-A))):
                    if c:
                        assert c > 0 and hh >= 0 and jj+hh <= s
                        assert abs(2*jj+hh-s) <= 1
                        child[jj,hh] += w*c
            atoms[s,k] = child
        poly = [0]*(s+1)
        for (j,h), w in atoms[s,k].items():
            for i in range(h+1):
                poly[j+i] += w*comb(h,i)
        seq = [r**k*(r+1)**(s-k) for r in range(s+1)]
        diff = [(-1)**v*comb(s+1,v) for v in range(s+1)]
        direct = [sum(diff[v]*seq[i-v] for v in range(i+1)) for i in range(s+1)]
        assert poly == direct
        checked += 1
print("Exact univariate atom decompositions verified:", checked)

# Products multiply atoms. All atoms with positive (1+t)-exponent
# divide positively. For the residual monomials the exponent i must satisfy
# n-2 <= 2*i <= n+2, where n is the total number of box coordinates.
for parity in (0,1):
    offsets = [i for i in range(-2,3) if abs(2*i-parity) <= 2]
    print("n=2r+"+str(parity), "residual monomial degrees relative to r:", offsets)

c,a,b = 7391150080,3786063872,486883328
g = gcd(c,gcd(a,b))
print("Exceptional grid root equation, a*u+b*v=c in lowest terms:", a//g,b//g,c//g)
```
