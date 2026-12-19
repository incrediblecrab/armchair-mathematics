```python
from itertools import combinations
from functools import reduce
from math import gcd
import networkx as nx
import sympy as sp

# Resolve the entire identically rank-deficient fiber directly, including
# persistent repeated same-sign roots. All calculations here are over QQ.
x,t = sp.symbols("x t")
G = nx.from_graph6_bytes(b"I@UmfZr~_")
A = sp.Matrix(nx.to_numpy_array(G,nodelist=range(10),dtype=int).tolist())
b = sp.Matrix([184,8,8,184,184,184,184,13,13,x])
n = sum(b)
M = A*sp.diag(*b)
print("clique number",max(map(len,nx.find_cliques(G))),"mass",n)
# Only one column depends on x: determinant interpolation is affine.
f0 = M.subs(x,0).charpoly(t).as_expr()
f1 = M.subs(x,1).charpoly(t).as_expr()
F = sp.factor(f0+x*(f1-f0))
print("exact characteristic polynomial",F)
assert sp.expand(F.subs(x,552)-M.subs(x,552).charpoly(t).as_expr())==0

R = sp.Rational(2,3)
u = (1-(1+3*R)**-2)/R
C = [1,6-u,9-6*u,-9*u]  # g(z)=(1+3z)^2(1-u*z)
assert u==sp.Rational(4,3)

def prim(expr):
    P = sp.Poly(expr,x,domain=sp.QQ).clear_denoms()[1]
    return P.primitive()[1]

rows = []
for i in range(10):
    d = (A*b)[i]
    rows.append((("degree",i),prim(9*d*(n-b[i])-4*n**2)))
    # v_i' S^k v_i = [A W (A W)^k A]_ii/n^(k+1).
    v = A[:,i]
    z = (A[i,:]*sp.diag(*b))
    g = 0
    for k in range(4):
        g += C[k]*n**(3-k)*(z*v)[0]
        if k<3:
            v = (M*v).applyfunc(sp.expand)
    rows.append((("projector",i),prim(g-sp.Rational(4,9)*n**4)))

def signs(poly,a,b=None):
    if b is None:
        P = sp.Poly(poly.as_expr().subs(x,x+a),x)
    else:
        deg=poly.degree()
        P = sp.Poly(sum(c*(a+b*x)**j*(1+x)**(deg-j)
                        for (j,),c in poly.terms()),x)
    return list(map(int,P.all_coeffs()))

# Search for short Bernstein certificates on [0,a], [a,b], [b,infinity).
# A nonzero polynomial with all transformed coefficients <=0 is strictly
# negative in the open interval; endpoint values are checked separately.
def proof(a,b):
    for name,p in rows:
        c=signs(p,a,b)
        if max(c)<=0 and min(c)<0 and p.eval(a)<=0 and (b is None or p.eval(b)<=0):
            return name,list(map(int,p.all_coeffs())),c
    return None

cuts = list(range(0,751,25))+[1000]
best=None
for a in cuts:
    h=proof(a,None)
    if not h: continue
    l=proof(0,a) if a else None
    if a==0 or l:
        best=[(0,a,l),(a,None,h)] if a else [(0,None,h)]
        break
if best is None:
    for a in cuts[1:]:
        l=proof(0,a)
        if not l:continue
        for b1 in cuts:
            if b1<=a:continue
            m=proof(a,b1); h=proof(b1,None)
            if m and h:
                best=[(0,a,l),(a,b1,m),(b1,None,h)]
                break
        if best:break
print("whole-fiber certificate (interval, row, primitive coefficients, transformed coefficients):",best)

# Independently try a small *global* upper certificate for p itself, with
# no stationarity assumptions and no floating point. Use a weighted
# triangle neighborhood Gram plus a nonnegative diagonal correction.
# More generally any integer Z gives C=Z Z'/D PSD; the exact gap is
# 4*D^2*n^2 - 9*sum b_i b_j (D*A_ij+(ZZ')_ij)^2.
import numpy as np
B = np.array(A.tolist(),dtype=np.int64)
w = np.array([184,8,8,184,184,184,184,13,13,0],dtype=np.int64)
e = np.eye(10,dtype=np.int64)[9]
def coeff(K,D):
    v=4*D*D-9*K
    return [int(e@v@e),2*int(e@v@w),int(w@v@w)]
def positive(a,b,c):
    return a>=0 and c>0 and (b>=0 or (a>0 and 4*a*c>b*b))
found=None
for tri in combinations(range(10),3):
    if any(not B[i,j] for i,j in combinations(tri,2)):continue
    V=B[:,tri]
    Z=3*V-V.sum(1)[:,None]
    for num,den in ((1,1),(3,4),(2,3),(1,2),(4,5),(5,6)):
        D=9*den
        K=(D*B+num*(Z@Z.T))**2
        a,h,c=coeff(K,D)
        if positive(a,h,c):
            found=(tri,num,den,D,[a,h,c])
            break
    if found:break
print("single rational triangle-Gram certificate valid for every x>0:",found,flush=True)
```
