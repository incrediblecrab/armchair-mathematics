```python
import sympy as s

r = s.symbols("r", positive=True)
a, b = 1 + 1/r, -2*(r-1)
L = lambda v: s.Matrix([(v-(r-1))/r, v])
R = lambda v: s.Matrix([2*(v-b)/r, v])
Lam = s.diag(1, r)
F = s.factor

def check(X, p, J):
    assert F(sum(p)-1) == 0
    for i, x in enumerate(X):
        force = s.zeros(2, 1)
        for (j, k), w in J.items():
            if i == j:
                force += w*(x-X[k])
            elif i == k:
                force += w*(x-X[j])
        assert all(F(z) == 0 for z in force-p[i]*Lam*x)
    return tuple(F(sum(w*x[k]**2 for w, x in zip(p, X))) for k in (0, 1))

# Normalize the bridge cable to one before normalizing the total mass.
jl = (5*r-3)*(r-2)/(4*(r-1))
jr = (5*r-6)*(r-2)/(16*(r-1))
raw = [2*jl/r, (5*r-7)/(2*(r-1)), (5*r-4)/(8*(r-1)), 2*jr/r]
Z = sum(raw)
A0, B0 = check([L(-1), L(1), R(-2), R(2)], [p/Z for p in raw],
               {(0,1):jl/Z, (1,2):1/Z, (2,3):jr/Z})
print("Bridge A0, B0:", A0, B0)
print("2 - B0:", F(2-B0))

# Dictionary design for L(a)_u <= 0: a vertex, a vertex, an axis hit, a vertex.
# Across the right side, normal balance fixes each cable to L(a).
X = [L(a), R(b), R(0), R(2)]
ell, h, m = L(a)[0], R(0)[0], 2/r
d = F(R(a)[0]-ell)
pL = h/d
pZ = -pL*ell*(2-a)/(2*h)
pT = -pL*ell*a/(2*R(2)[0])
pD = -(a*pL+2*pT)/b
p = list(map(F, [pL,pD,pZ,pT]))
g = lambda v: F((R(v)[0]-m*r*v)/d)
J = {(0,1):F(pD*g(b)), (0,2):F(pZ*g(0)),
     (1,2):F(pZ*g(0)*a/(-b)), (1,3):F(pT*2*r/(2-b))}
AH, BH = check(X, p, J)
assert F(BH+a*b) == 0
print("High-B design: ell, d, g(b), g(0), g(2):", ell.factor(), d, g(b), g(0), g(2))
print("At r=4: sites", [tuple(x.subs(r,4)) for x in X])
print("  masses", [x.subs(r,4) for x in p])
print("  cables (zero-based)", {ij:w.subs(r,4) for ij,w in J.items()})
print("  raw moments", AH.subs(r,4), BH.subs(r,4))

# On the union of contact sides (a-v)*(R_u(v)-u) >= 0.
# Replacing Eu, Ev, Euv by zero gives its expectation m*(-a*b-B).
u, v, B = s.symbols("u v B")
poly = s.Poly((a-v)*(R(v)[0]-u), u, v)
expect = poly.coeff_monomial(1) + B*poly.coeff_monomial(v**2)
assert F(expect-m*(-a*b-B)) == 0
print("Sharp raw B bound at r=4:", (-a*b).subs(r,4))

# Below r=1+sqrt(2), L crosses u=0; the vertical axis pair is in the dictionary.
top = r-1
assert F(L(top)[0]) == F(R(b)[0]) == 0
pv = [-b/(top-b), top/(top-b)]
AV, BV = check([L(top),R(b)], pv, {(0,1):r*pv[0]*pv[1]})
assert F(AV) == 0 and F(BV+b*top) == 0

horiz = [L(0), R(0)]
ph = [h/(h-L(0)[0]), -L(0)[0]/(h-L(0)[0])]
AX, BX = check(horiz, ph, {(0,1):ph[0]*ph[1]})
for highA, highB in [(AH,BH), (AV,BV)]:
    w = F(B0/highB)
    assert F(w*highA+(1-w)*AX-A0) == 0 and F(w*highB+(1-w)*BX-B0) == 0
print("At r=4: weight on high-B design:", F(B0/BH).subs(r,4))
print("Branch comparisons BH-2 and BV-2:", F(BH-2), F(BV-2))
print("Universal side-slack bound: A +", 2/r**2, "* B <=", AX)
assert F(A0+2*B0/r**2-AX) == 0
print("Verified exact force and moment identities in both parameter branches.")
```
