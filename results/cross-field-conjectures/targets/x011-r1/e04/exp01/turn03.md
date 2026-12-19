```python
from fractions import Fraction as F
from math import comb
from collections import Counter
import sympy as sp

# Replay the n=8 optimized-smoothing certificate from its knot-square definition.
def inverse_bernstein(d):
    m = sp.Matrix(d+1, d+1, lambda i,j:
        comb(d,j)*sp.Rational(i,d)**j*(1-sp.Rational(i,d))**(d-j))
    return [[F(int(x.p), int(x.q)) for x in row] for row in m.inv().tolist()]

I4, I2 = inverse_bernstein(4), inverse_bernstein(2)

def coefficients(values):
    a = [[sum(I4[i][l]*values[l][j] for l in range(5))
          for j in range(3)] for i in range(5)]
    return [sum(row[l]*I2[j][l] for l in range(3))
            for row in a for j in range(3)]

n = 8
beta = F(n*comb(n,n//2),2**n)
umax = n/beta**2-1
assert beta == F(35,16) and umax == F(823,1225)
assert n*(1+umax) < n*n  # The minimizing tau cannot exceed the appended knot n.

counts = Counter()
by_k = []
for k in range(n):
    atoms = []
    for j in range(k+1):
        m = 2*j-k
        atoms.append((abs(m), 1 if m >= 0 else -1, F(comb(k,j),2**k)))
    atoms.sort(key=lambda z: z[0]+F(z[1],2))
    knots = [(c,s) for c,s,w in atoms] + [(n,0)]
    assert sum(w for c,s,w in atoms)==1
    assert all(c+s*r <= e+v*r for (c,s),(e,v) in zip(knots,knots[1:])
               for r in (0,1))
    start = counts.copy()
    for i,((c,s),(e,v)) in enumerate(zip(knots,knots[1:])):
        counts["squares"] += 1
        def value(r,t):
            low,high = c+s*r,e+v*r
            tau = low+(high-low)*t
            D = n-(k+r)**2/n
            V = sum(w*(tau**2-(a+b*r)**2) for a,b,w in atoms[:i+1])
            L = tau*sum(w for a,b,w in atoms[:i+1]) + sum(
                w*(a+b*r) for a,b,w in atoms[i+1:])
            return beta**2*(D+V)-D*L**2, V-umax*D

        stack = [(F(0),F(1),F(0),F(1),0)]
        while stack:
            a,b,l,h,d = stack.pop()
            grid = [[value(a+(b-a)*ii/4,l+(h-l)*jj/2)
                     for jj in range(3)] for ii in range(5)]
            for j,label in enumerate(("H nonnegative","outside u region")):
                if min(coefficients([[p[j] for p in row] for row in grid])) >= 0:
                    counts[label] += 1
                    counts["max depth"] = max(d,counts["max depth"])
                    break
            else:
                assert d < 12, (k,i,a,b,l,h)
                rm,tm = (a+b)/2,(l+h)/2
                stack.extend((a0,b0,l0,h0,d+1)
                    for a0,b0 in ((a,rm),(rm,b))
                    for l0,h0 in ((l,tm),(tm,h)))
    by_k.append((k,counts["squares"]-start["squares"],
                 counts["H nonnegative"]-start["H nonnegative"],
                 counts["outside u region"]-start["outside u region"]))

print("n=8 replay:",dict(counts))
print("(k, squares, H leaves, excluded leaves):",by_k)
print("Published-log counts reproduced:",counts == Counter({
    "squares":36,"H nonnegative":108,"outside u region":69,"max depth":5}))
print("At uD=0 handle q=1 by scalar convexity, or ell=n by collinearity.")
print("For n=8,9 the mean score cap is",F(1,2)+beta/(2*n))
```
