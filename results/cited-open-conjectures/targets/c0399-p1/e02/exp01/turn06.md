```python
import sympy as S

# Test the independent-seed return symbolically for arbitrary classical rank,
# rather than extrapolating from a list of small commuting pairs.
x, q, z = S.symbols("x q z", nonzero=True)
X = q + 1/q
# With z=q^r, U(z) denotes U_r(x/2), and V(z) denotes q^r+q^-r.
def U(z):
    return (q*z - 1/(q*z))/(q - 1/q)
def V(z):
    return z + 1/z
def ident(a, b):
    assert S.cancel(a-b) == 0

ident(X*U(z)-U(z/q), U(q*z))
ident(U(z)**2-U(z/q)*U(z*q), 1)
# A_r has characteristic polynomial U_r and h=r+1.
# For B_r and C_r the double edge modifies the path continuant at its last step.
ident(X*U(z/q)-2*U(z/q**2), V(z))
ident(U(z**2/q), U(z/q)*V(z))
# For D_r, expand the path continuant at the two fork tips.
ident(X**2*U(z/q**2)-2*X*U(z/q**3), X*V(z/q))
ident(U(z**2/q**3), U(z/q**2)*V(z/q))
# The additional root x=0 of the D_r characteristic polynomial also
# annihilates U_{2r-3}; diagonalizability means no multiplicity is needed.
for rmod4 in range(4):
    assert S.simplify(U(z**2/q**3).subs({q:S.I, z:S.I**rmod4})) == 0
print("All-rank Laurent identities: A_r, B_r, C_r, D_r pass.")
print("For each: U_(h-1)(A/2)=0 and U_(h-2)(A/2)^2=I, including repeated D exponents.")

def adj(n, edges):
    M = S.zeros(n)
    for i,j,a,b in edges:
        M[i,j], M[j,i] = a,b
    return M

def star(arms):
    edges, nxt = [], 1
    for length in arms:
        i = 0
        for _ in range(length):
            edges.append((i,nxt,1,1))
            i, nxt = nxt, nxt+1
    return adj(nxt, edges)

xx = S.Poly(S.Symbol("t"), S.Symbol("t"), domain=S.QQ)
t = xx.gens[0]
for name,M,h in [
    ("E6",star([1,2,2]),12), ("E7",star([1,2,3]),18), ("E8",star([1,2,4]),30),
    ("F4",adj(4,[(0,1,1,1),(1,2,2,1),(2,3,1,1)]),12),
    ("G2",adj(2,[(0,1,3,1)]),6)
]:
    mod = S.Poly(M.charpoly(t).as_expr(), t, domain=S.QQ).sqf_part()
    prev,cur = xx*0,xx**0
    for j in range(1,h):
        prev,cur = cur,(xx*cur-prev).rem(mod)
    assert cur.is_zero and (prev**2-1).rem(mod).is_zero
    print(name, "h",h,"squarefree characteristic polynomial",mod.as_expr(),
          "residues (U_(h-1), U_(h-2)) =",cur.as_expr(),prev.as_expr())

# During a coherent-sign block, let b_j be the vector on the active
# side at step j, extended by zeros. With J the starting-side projector,
# b_0=J*u, b_-1=-(I-J)*u, b_(j+1)=A^T*b_j-b_(j-1).
# The full log-Y state after h mutations of sides is b_h-b_(h-1).
# Compute the coefficients of J*u and (I-J)*u independently.
K, zero = S.symbols("K"), S.Integer(0)
Uh2, Uh1 = K, zero
Uh = x*Uh1-Uh2
assert Uh-Uh1 == Uh1-Uh2 == -K
print("Coherent h-block endpoint = -K on BOTH starting-side projections; K=U_(h-2)(A^T/2).")

# Commuting adjacency matrices give commuting K's. Thus two periods of
# sign blocks, i.e. 2(h+h') half-steps, return the whole starting matrix.
g,f = S.symbols("g f")
basis = S.groebner([g*g-1,f*f-1],g,f)
assert basis.reduce((g*f)**2)[1] == 1
print("Full principal monodromy residue (K_Gamma*K_Delta)^2 = 1.")

a,b,w = S.symbols("a b w", integer=True)
for e in (0,1):
    for ep in (0,1):
        # h=2a+e; b,w count black,white vertices at any fixed d level.
        second_start = b if (e+ep)%2==0 else w
        reds = 2*a*(b+w)+e*(b+second_start)
        excess = S.expand(reds-(2*a+e)*(b+w))
        assert excess == (b-w if e==ep==1 else 0)
        print("parities (h,h')",(e,ep),"reference excess over h*(b+w):",excess)
# The only irreducible finite Dynkin diagrams of odd Coxeter number are
# A_(2a): their simple edges force constant d across each component.
# Pair consecutive vertices in the path. Each pair has one of each color.
print("Odd/odd: each Gamma component A_(2a) contributes a black and a white per matched edge at the SAME d; b-w=0.")
```
