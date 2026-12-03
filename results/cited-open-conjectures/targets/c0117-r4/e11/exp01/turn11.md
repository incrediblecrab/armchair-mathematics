```python
from math import comb, factorial
from collections import defaultdict
import sympy as sp

# Get the moments used in the marked latest-hit group directly from
# bounded-width counts, without recovering them from the margin being tested.
# On shapes with at most j columns, let U be restricted up, v=U^s empty.
# The vector (s+1)v-DUv equals f^{T(p)} on width j and zero below it,
# where T appends a column of height 1. [D,U] projects onto width < j.
rows = [{(): 1}]
for n in range(1, 25):
    nxt = defaultdict(int)
    for p, f in rows[-1].items():
        nxt[p+(1,)] += f
        for i, a in enumerate(p):
            if not i or p[i-1] > a:
                nxt[p[:i]+(a+1,)+p[i+1:]] += f
    assert sum(x*x for x in nxt.values()) == factorial(n)
    rows.append(nxt)

F = [[sum(f*f for p,f in row.items() if len(p)<=j)
      for j in range(len(rows))] for row in rows]
checked = 0
for n in range(1, len(rows)-2):
    for j in range(1, n+1):
        block = [(p,f) for p,f in rows[n].items() if len(p)==j]
        A = (n+1)*F[n][j]-F[n+1][j]
        V = (n+1)**2*F[n][j]-2*(n+1)*F[n+1][j]+F[n+2][j]-F[n+1][j-1]
        assert A == sum(f*rows[n+1][p+(1,)] for p,f in block)
        assert V == sum(rows[n+1][p+(1,)]**2 for p,f in block)
        checked += 1
print("Direct first/second moment identities: verified blocks",checked)

# Width 2, ALL first-hit cohorts: lower width 1 has L=1,q=s-1,Y=(s-1)^2.
# Each upper shape is (s-b,b) in column coordinates. Its q-covector divided
# by f is 1/(s-1) if b=1, zero otherwise. The g-covector/f is G below.
# Test the symbolic factorization proving the worst endpoint is b=1.
s,b = sp.symbols("s b", integer=True, positive=True)
G = (s+1)*(s-b+1)*b/((s-b+2)*(b+1))-1
excess = sp.factor(2*G-(s-2))
assert sp.cancel(excess-(b-1)*(s+2)*(s-b)/((b+1)*(s-b+2))) == 0
latest = sp.factor((s+1)-(s-1)**2+(2*s-1)*G.subs(b,1)-s/(s-1))
assert sp.cancel(latest-(s-2)*(s+1)/(2*(s-1))) == 0
print("k=2, twice excess of endpoint g/f over latest:",excess)
print("k=2, sharp lower bound for each marked group/H_r:",latest)

# Width 3, latest hit: j=2 bounded counts are Catalan. Seek a single
# nonnegative-polynomial certificate on a whole infinite size range for
# the uncorrected second-moment bound on the marked group (theta,phi)=(0,1).
# The hook ratio f^{TT(p)} f^p/(f^{T(p)})^2 >= (s+1)/(2s), |p|=s-1.
C,x,y = sp.symbols("C x y")
ratio = lambda n: 2*(2*n+1)/(n+2)
C0 = C                         # C = Catalan(s-1)
C1 = ratio(s-1)*C0
C2 = ratio(s)*C1
C3 = ratio(s+1)*C2
L0,L = C0-1,C1-1
A0,A = s*C0-C1,(s+1)*C1-C2
V0 = s*s*C0-2*s*C1+C2-1
V = (s+1)**2*C1-2*(s+1)*C2+C3-1
base = A0*((s+1)*L+A-V)-s*A*L0
coef = 2*A-L
bound = sp.cancel(base + coef*(s+1)*V0/(2*s))
num,den = map(sp.factor,sp.fraction(bound))
print("k=3 latest lower bound denominator:",den)
assert sp.Poly(den,s).LC()>0 and min(sp.Poly(den,s).all_coeffs())>=0

def cat(n):
    return comb(2*n,n)//(n+1)

cert = None
for anchor in range(3, 26):
    # For integer s>=anchor, x=s-anchor and y=C_{s-1}-C_{anchor-1}
    # are both nonnegative. Check every monomial, not sampled values.
    shifted = sp.Poly(num.subs({s:x+anchor,C:y+cat(anchor-1)}),x,y)
    if min(shifted.coeffs())>=0:
        cert = anchor, shifted
        break
if cert:
    anchor,poly = cert
    print("k=3 infinite latest-group certificate: s >=",anchor,
          "constant =",poly.nth(0,0),"degree (x,y) =",poly.degree_list(),
          "nonzero coefficients =",len(poly.terms()),"minimum =",min(poly.coeffs()))
else:
    anchor = 15
    print("No coefficientwise certificate with tested shifts")

for n in range(3,anchor):
    parents = [(p,f) for p,f in rows[n-1].items() if len(p)==2]
    D = sum(f*rows[n+1][p+(1,1)] for p,f in parents)
    subs={s:n,C:cat(n-1)}
    z=base.subs(subs)+coef.subs(subs)*D
    print("s =",n,"k=3 latest group: exact",z,"uncorrected bound",bound.subs(subs))
```
