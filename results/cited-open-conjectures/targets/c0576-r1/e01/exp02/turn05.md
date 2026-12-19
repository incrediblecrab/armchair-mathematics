```python
import sympy as S

def C2(t): return S.Rational(1, 2)*t*(t-1)
def C3(t): return S.Rational(1, 6)*t*(t-1)*(t-2)
def identity(expr): assert S.expand(expr) == 0
def orthant(label, expr, *variables):
    p = S.Poly(S.expand(expr), *variables)
    assert all(c >= 0 for c in p.coeffs())
    print(label, "| minimum coefficient:", min(p.coeffs(), default=0),
          "| constant:", p.coeff_monomial(1))

k,X,Y,Z,U,W,Q = S.symbols("k X Y Z U W Q")
A = C2(k-1)
# U,W,Q are the elementary symmetric sums off a single saturated edge XY.
e1 = X+Y+U
e2 = X*Y+(X+Y)*U+W
e3 = X*Y*U+(X+Y)*W+Q
P = C3(k-1)-C3(k)+A*e1-C2(k)*(X+Y)+(k-1)*e2-k*X*Y+e3
V = 3*k**2*U+6*k*(e2-X*Y)+6*e3
identity(P-((U-1)*(A+(k-1)*(X+Y)+X*Y)+(k-1+X+Y)*W+Q))
identity(V-(3*U*(k**2+2*k*(X+Y)+2*X*Y)+6*(k+X+Y)*W+6*Q))
print("Single saturated edge, k>=1: V>0 iff U>=1, which makes P>=0.")

# k=0: V=6e3. If big, select three positive pair heights and
# write them as 1+X,1+Y,1+Z. U,W,Q now refer to all remaining heights.
f,g,h = 1+X,1+Y,1+Z
r1,r2,r3 = f+g+h, f*g+f*h+g*h, f*g*h
orthant("k=0, every big configuration",
        -1+(r1+U)-(r2+r1*U+W)+(r3+r2*U+r1*W+Q),X,Y,Z,U,W,Q)

# A single set of inequalities now covers every number of leaves and
# arbitrarily large integral edge penalties at the minimal corners.
x,y = S.symbols("x y")
for parity in (0,1):
    # A paying leaf has both incident weights <=floor((k-1)/2)=x.
    kk = 2*x+1+parity
    orthant("paying leaf uses at most A/2, parity "+str(parity),
            C2(kk-1)/2-2*C2(x),x)

# All edges s<=k-3: sum(s^2)<=k(k+B), by multiplying each cover
# constraint by s and using the vertex row bounds. Thus the cubic cost
# is <=C3(k-1)*(1+B/k); the B-dependent part uses at most B*A/2.
s=3+x
kk=s+3+y
orthant("small edge: C3(s)/s^2 <= C3(k-1)/k^2",
        s**2*C3(kk-1)-kk**2*C3(s),x,y)
orthant("small edges: C3(k-1)/k <= A/2",
        kk*C2(kk-1)/2-C3(kk-1),x,y)

# Otherwise the largest edge is t=k-q, q<=2. Disjoint edges have
# zero cubic cost. In either residual endpoint row, allow d free units
# on any one entry s>=3, and charge all remaining units at A/2.
for q in (0,1,2):
    kk=s+y+q
    d=max(1,q)
    orthant("residual row charge, q="+str(q),
            C2(kk-1)*(s-d)/2-C3(s),x,y)

# Check the worst-case remaining corner budget. O=isolate mass, C=paying
# leaf mass. Rows outside the largest edge have budgets q+O, q+O+C.
O,C=S.symbols("O C")
for q in (1,2):
    kk=3+x+q
    aa=C2(kk-1)
    margin=(C3(kk-1)-C3(kk-q)+(O+C)*aa-C*aa/2
            -(2*O+C)*aa/2)
    orthant("total corner margin, q="+str(q),margin,x,O,C)

kk=3+x
aa=C2(kk-1)
# For O>=1 both rows get one free unit. For O=0 only the overloaded
# leaf row can be nonempty; no paying leaf meets a nonzero edge.
identity(C3(kk-1)-C3(kk)+(O+C)*aa-C*aa/2-(2*O+C-2)*aa/2)
orthant("saturated O=0, B=1+y", C3(kk-1)-C3(kk)+(1+y)*aa-y*aa/2,x,y)

print("Labelled big-nef totals by n:",
      [sum(v) for v in ([1,55,403,1833,6543,19909,53793,132348,301596,644580,1304369,2517949],
                        [1,120,1142,6763,31047,119617,402685],
                        [1,234,2862,21710,125631])])
```
