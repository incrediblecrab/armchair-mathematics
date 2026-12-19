```python
from fractions import Fraction
from itertools import combinations
from collections import defaultdict, Counter
import sympy as sp

rows = {-1: [-4,-1,2,5], 0: [x for x in range(-11,12,2) if x != 1],
        1: [-5,-2,1,4], 2: [-1]}
points = [(x,y) for y,xs in rows.items() for x in xs]
pairs = defaultdict(list)
for (x,y),(X,Y) in combinations(points,2):
    if Y != y:
        pairs[Fraction(X-x,Y-y)].append(((x,y),(X,Y)))
boundary = [-6,5,-3,2,-4,3]
for s in boundary+[-1,0]:
    types = Counter((p[1],q[1]) for p,q in pairs[s])
    groups = defaultdict(list)
    for x,y in points:
        groups[x-s*y].append((x,y))
    special = [v for v in groups.values() if len(v)>1 and any(y==2 for x,y in v)]
    print("s",s,"pair types",dict(types),"apex line",special)
    if s in boundary:
        assert max(map(len,groups.values())) == 2
        assert special == [[(-1-2*s,0),(-1,2)]]
assert all(all((p[1],q[1])==(-1,1) for p,q in ps)
           for s,ps in pairs.items() if s.denominator!=1)

# H_s = sum t_i K_{s+5-3i}. Test all active coefficient indices, including
# s=3 (the additional boundary that may kill the r=1 branch).
def active(s,r):
    return [(i,s+5-3*i) for i in range(4-2*r)
            if -1 <= s+5-3*i <= 1+6*r and (s+5-3*i)%2]
for r in (0,1):
    print("r",r,"(t-index,K-index)",{s:active(s,r) for s in boundary+[-1,0]})

# Symbolic Laurent-monomial calculation in the fraction field, carrying D and
# D* independently. For r=1, c=g*b*, e=g*a*, K7=g^2*P*, P=K_-1.
a,b,A,B,g,t,u,T,U,P,Q,D,E,C,J = sp.symbols(
    "a b ast bst g t0 t1 t0st t1st P Pst D Dst C Cst", nonzero=True)
c,e = g*B,g*A
cs,es = b/g,a/g
# H_s^2 = D M_-1-2s^*; U,T are starred t1,t0.
M11s = t**2*P**2/D
Mn11 = U**2/g**4*P**2/E
M5 = U**2*Q**2/E
Mn5s = t**2*g**4*Q**2/D
M5s = u**2*P**2/D
Mn5 = T**2/g**4*P**2/E
ratio = g**4*Q**2/P**2
assert sp.cancel(M5/Mn11-ratio)==sp.cancel(Mn5s/M11s-ratio)==0
# Thus K_-11=0 kills the two nuisance terms in K5. Its reflected
# version also kills the two nuisance terms in K1.
assert sp.cancel((a**2*M5+c**2*Mn5s)-ratio*(a**2*Mn11+c**2*M11s))==0
assert sp.cancel((b**2*Mn5+e**2*M5s)-g**2*(cs**2*Mn5+ A**2*M5s))==0
H = {0:t*b**2*C, -1:u*c**2*J, 3:u*b**2*C, -4:t*c**2*J}
print("r=1 reduced H:",H)
print("r=1 boundary quotient from K_-11:",
      sp.factor((a**2*Mn11)/(c**2*M11s)))

# Exact width elimination. Variables are widths; x=w(t0), y=w(t1),
# a0=w(a), b0=w(b)=w(c), k=w(C), d=w(D), m=w(M_-7).
x,y,a0,b0,k,d,m=sp.symbols("x y a0 b0 k d m")
r1eq=[
    a0+y-b0-x,                  # extreme K_-11 after boundary substitution
    d-2*(x+2*b0)-k,             # coincident extrema at s=0
    d+(y+2*a0)-3*(y+2*b0+k),   # s=-1: D L_2^* = H_-1(Z^3)
    d+m-2*(y+2*b0+k),          # s=3: D M_-7^* = H_3^2
]
r1=sp.solve(r1eq,(y,k,d,m),dict=True)[0]
print("r=1 width solution:",r1)
assert r1[m]==0
# r=0: w(U)=w(V); t1 and t2 have equal widths by M5, M_-5.
p,q,v=sp.symbols("w_t1 w_t2 w_root")
r0eq=[p-q, d-2*(q+2*v)-k, d+(p+2*v)-3*(p+2*v+k)]
r0=sp.solve(r0eq,(p,d,k),dict=True)[0]
print("r=0 width solution:",r0)
assert r0[k]==0

# s=3 now gives D times a monomial = H_3^2. The order of vanishing
# at Z=1 is the same for H_3 and H_-1 (the differing factors are
# reciprocal), and dilation by 3 preserves this order in characteristic 2.
# Check the resulting valuation equations symbolically, not on a height box.
vD,vH,vL=sp.symbols("ord_D ord_H ord_L2")
val=sp.solve([vD-2*vH,vD+vL-vH],(vH,vL),dict=True)[0]
print("r=1 valuation solution:",val)
assert val[vL]==-vD/2
Z=sp.symbols("Z")
for width in range(1,129):
    f=sp.Poly(1+Z**width,Z,modulus=2)
    order=0
    while f.eval(1)==0:
        f=f.exquo(sp.Poly(Z+1,Z,modulus=2))
        order+=1
    assert order==width & -width
print("doubleton binomial valuation positive; r=1 would require negative ord(L2)")
```
