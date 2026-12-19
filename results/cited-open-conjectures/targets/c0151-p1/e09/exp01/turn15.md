```python
from itertools import combinations
from math import factorial
import networkx as nx
import sympy as sp

# On the identically rank-deficient fiber, test the positive sign-factor
# value itself. Eliminate all possible contacts with a rational threshold.
x,t = sp.symbols("x t")
G = nx.from_graph6_bytes(b"I@UmfZr~_")
A = sp.Matrix(nx.to_numpy_array(G,nodelist=range(10),dtype=int).tolist())
b = [184,8,8,184,184,184,184,13,13,x]
N = sum(b)
assert max(map(len,nx.find_cliques(G))) == 3 and N == x+962
M = A*sp.diag(*b)
def at(v):
    return sp.Poly(M.subs(x,v).charpoly(t).as_expr(),t,domain=sp.ZZ)
P0,P1 = at(0),at(1)
f = sp.gcd(P0,P1).monic()
q0,q1 = [P.set_domain(sp.QQ).exquo(f) for P in (P0,P1)]
q = sp.Poly(q0.as_expr()+x*(q1-q0).as_expr(),t)
assert (f.degree(),q.degree()) == (4,6)
assert sp.expand((f.as_expr()*q.as_expr()).subs(x,552)-at(552).as_expr())==0

def posboxes(poly,eps):
    out=[]
    for (l,r),m in poly.intervals(eps=eps):
        if r<=0:
            continue
        assert l>=0
        out += [(l,r)]*m
    return out

fb = posboxes(f,sp.Rational(1,100000))
K = int(sp.ceiling(sum(r*r for l,r in fb)))
def qboxes(v):
    return posboxes(sp.Poly(q.as_expr().subs(x,v),t,domain=sp.QQ),sp.Rational(1,1000))
assert len(fb)==2 and len(qboxes(1))==3
print("fixed positive-root boxes",fb,"integer upper bound on their square sum",K,flush=True)

# The additive third compound of C^2 has as eigenvalues the 20 sums of
# three squared sextic roots, including the sum selected by the sign factor.
U = list(combinations(range(6),3))
ui = {s:i for i,s in enumerate(U)}
def add3(B):
    D = sp.zeros(len(U))
    for j,s in enumerate(U):
        for h,k in enumerate(s):
            for i in range(6):
                if i!=k and i in s:
                    continue
                z=s[:h]+(i,)+s[h+1:]
                sign=(-1)**sum(z[a]>z[b] for a,b in combinations(range(3),2))
                D[ui[tuple(sorted(z))],j]+=sign*B[i,k]
    return D

C=sp.zeros(6)
for i in range(5): C[i+1,i]=1
for i in range(6): C[i,5]=-q.nth(i)
D=add3((C*C).applyfunc(sp.expand))
assert all(sp.degree(v,x)<=2 for v in D if v!=0)
d=20
Ds=[D.subs(x,i) for i in range(42)]
Id=sp.eye(d)
def certificate(alpha):
    a,h=map(int,alpha.as_numer_denom())
    vals=[int(((a*(i+962)**2-h*K)*Id-h*Ds[i]).det(method="domain-ge")) for i in range(42)]
    # Determinant degree <= 40. Reconstruct in the falling-factorial basis.
    H=sp.Poly(0,x,domain=sp.QQ)
    B=sp.Poly(1,x,domain=sp.QQ)
    for j in range(41):
        H+=B*sp.Rational(vals[0],factorial(j))
        vals=[v-u for u,v in zip(vals,vals[1:])]
        B*=sp.Poly(x-j,x)
    assert vals==[0]
    H=H.clear_denoms()[1].primitive()[1]
    assert H.degree()==40
    roots=H.intervals(inf=0,eps=sp.Rational(1,4))
    # For 0<=z<=u, S(z)=T S(u) T for a diagonal contraction T. By
    # min-max each positive eigenvalue is nondecreasing with u. Subtracting
    # the fixed quartic contribution gives monotonicity of the sextic sum.
    boxes=[(0,0)]+[(int(sp.floor(l)),int(sp.ceiling(r))) for (l,r),_ in roots]
    proof=[]
    for l,r in boxes:
        eu=qboxes(r)
        ceiling=int(sp.ceiling(sum(v*v for u,v in eu)))
        gap=a*(l+962)**2-h*(K+ceiling)
        proof.append((l,r,ceiling,gap))
    print("threshold",alpha,"nonnegative determinant roots (distinct, with multiplicity)",
          (len(roots),sum(m for _,m in roots)),
          "certificates (left,right,sextic square-sum upper,integer slack)",proof,flush=True)
    # Positivity at zero plus exclusion of all contacts proves the strict
    # bound at every x>0, not just at stationary x.
    return all(z[-1]>0 for z in proof)

for alpha in [sp.Rational(4,9),sp.Rational(3,7)]:
    print("entire rank-deficient fiber strictly below",alpha,certificate(alpha),flush=True)
```
