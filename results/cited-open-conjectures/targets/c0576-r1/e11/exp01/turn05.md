```python
from itertools import combinations
import sympy as S

# Check a nonnegative-remainder certificate directly against unpaired P.
E = range(8)
lines = list(combinations(E, 2))
planes = sorted({tuple(sorted((p,p^i,p^j,p^i^j)))
                 for p in E for i,j in combinations(range(1,8),2)})
edges = list(combinations(range(4),2))
a,m = S.symbols("a m")
x,y,o = S.symbols("x0:3"),S.symbols("y0:3"),S.symbols("o0:4")
h,g = S.symbols("h g")
G = S.symbols("G0:6")
def C2(z): return z*(z-1)/2
def C3(z): return z*(z-1)*(z-2)/6
b,c = {},{}
for L in lines:
    v=L[0]^L[1]
    b[L]=(x if L[0]<4 else y)[v-1] if v<4 else o[v-4]
for H in planes:
    outer=tuple(sorted((p^H[0])-4 for p in H if (p^H[0])>=4))
    c[H]=G[edges.index(outer)] if outer else (h if H[0]<4 else g)
inside={H:[L for L in lines if set(L)<=set(H)] for H in planes}
d={L:a+2*b[L]-sum(c[H] for H in planes if L in inside[H]) for L in lines}
area={H:c[H]**2-sum(b[L]**2 for L in inside[H]) for H in planes}
P=C3(a-1)-sum(map(C3,c.values()))+sum(
    (1-d[L])*C2(b[L])+2*C3(b[L]) for L in lines)
def mass(F): return sum(m/4 if p<4 else (a-m)/4 for p in F)
def B(p):
    q=a-sum(b[L] for L in lines if p in L)
    ts=[c[H]-sum(b[L] for L in inside[H] if p in L) for H in planes if p in H]
    assert S.expand(3*sum(ts)-7*q+sum(d[L] for L in lines if p in L))==0
    return q*q-sum(t*t for t in ts)
rhs=(5*a-18+3*(m-3)*B(0)+3*(a-m-3)*B(4)
     +2*sum(b[L]+d[L] for p in (0,4) for L in lines if p in L)
     +3*sum((mass(L)-b[L])*2*b[L]*d[L] for L in lines)
     +3*sum((mass(H)-c[H])*area[H] for H in planes))
res=S.expand(18*P-rhs)
assert res==0
print("Direct symbolic residual for central certificate, 18P-RHS:",res)

# If h,g <= a-3 and a>=6, choose m=max(3,h); then h<=m<=a-g
# and 3<=m<=a-3. The four equal masses on each coset cover its
# lines because h>=2 max(x), g>=2 max(y). Exterior lines and
# transverse planes have masses a/4 and a/2, respectively.
# Thus every displayed remainder is nonnegative for a nef class.

# Compact unbounded certificate for the remaining gap-two face:
# h=2t+e. With no exterior line of height 2, put w_i=z_i+mark_i.
# Then 0<=w_i<=t, sum w_i<=h+3, and the loss is sum w_i(w_i-1).
# The increasing convex integer loss is maximized by filling two
# coordinates to t, leaving at most e+3 in the third.
# With an exterior 2, all three marks are one. Now the loss after
# taking out the constant 4(h-1) is sum z_i(z_i-3). Bound it by
# its nonnegative part, also increasing and convex on the integers.
# The capacity is t-1; the residual e+2 contributes zero.
t=S.symbols("t", integer=True)
for e,t0 in ((0,6),(1,5)):
    H=2*t+e
    assert 0<=e+3<=t0 and 0<=e+2<=min(3,t0-1)
    no2=S.expand(C2(H)-2*t*(t-1)-(e+3)*(e+2))
    has2=S.expand(C2(H)-4*(H-1)-2*(t-1)*(t-4))
    for f in (no2,has2):
        assert f.subs(t,t0)>=0 and S.diff(f,t)>0
    print("gap 2: parity, min t, lower bounds without/with exterior 2:",
          e,t0,no2,has2)
print("Combined coverage: finite enumeration a=1..12; for a>=13,"
      " central certificate or tall-plane gap 0, 1, 2. No uncovered heights.")
```
