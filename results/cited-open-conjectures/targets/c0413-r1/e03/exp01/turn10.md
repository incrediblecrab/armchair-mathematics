```python
from itertools import permutations, combinations
from math import gcd, lcm
import sympy as s
from sympy.matrices.normalforms import hermite_normal_form

E = tuple(range(5))
S = list(permutations(E))
A = [g for g in S if sum(g[i]>g[j] for i in E for j in range(i+1,5))%2 == 0]
def mul(g,h): return tuple(g[i] for i in h)
def conj(x,g): return tuple(g[x[g.index(i)]] for i in E)
K = sorted({conj((0,2,1,4,3),g) for g in A})
h = (1,0,2,4,3)
T = [[K.index(conj(x,y)) for y in K] for x in K]
def orbits(a): return sorted({tuple(sorted({i,a[i]})) for i in range(len(a))})
O = orbits([K.index(conj(x,h)) for x in K])
d = len(O)
C = [E]
for _ in range(4): C.append(mul((1,2,3,4,0),C[-1]))
Cs = sorted({tuple(sorted(conj(x,g) for x in C)) for g in A})
def six(g): return tuple(Cs.index(tuple(sorted(conj(x,g) for x in c))) for c in Cs)
def action_matrices(action):
    oh = orbits(action(h))
    anchor = next(c for c in oh if len(c)==1)
    rem = [c for c in oh if c!=anchor]
    V = s.Matrix([[int(i in c)-len(c)*int(i in anchor) for c in rem]
                  for i in range(len(action(h)))])
    rows = [c[0] for c in rem]
    return [V.extract([action(g)[i] for i in rows],range(len(rem))) for g in K]

# In the forced-h, natural-active case, the two mod-5 seeds from turn 9
# can be compared with the rational augmentation-zero DQ3 points.
triples = sorted({tuple(sorted((h,g,conj(g,h)))) for g in K
                  if g!=h and conj(h,g)==conj(g,h) and conj(g,h)!=g})
centers = []
for H in triples:
    a = [3*int(x==h)-int(x in H) for x in K]
    assert sum(a)==0 and all(a[i]==a[o[0]] for o in O for i in o)
    centers.append(tuple(a[o[0]] for o in O))
cent = [g for g in S if conj(h,g)==h]
assert len(centers)==2
orb = {tuple((3*int(conj(K[o[0]],g)==h)-int(conj(K[o[0]],g) in triples[0]))
             for o in O) for g in cent}
assert orb==set(centers)
print("orbit coordinates",O,"centers for y=3u",centers,
      "seeds for u modulo 5", [tuple(2*i%5 for i in a) for a in centers],flush=True)

X = s.symbols('y:'+str(d))
u = [next(X[j] for j,o in enumerate(O) if i in o) for i in range(15)]
R4,R5 = action_matrices(lambda g:g),action_matrices(six)
B4 = sum((a*b for a,b in zip(u,R4)),s.zeros(2))-3*s.eye(2)
B5 = sum((a*b for a,b in zip(u,R5)),s.zeros(3))-3*s.eye(3)
w = [-3*t for t in u]
for i in range(15):
    for j in range(15): w[T[i][j]] += u[i]*u[j]
eq = [sum(u)]+[w[o[0]] for o in O]+[B4.det()]
eq += [B5.extract(i,j).det() for i in combinations(range(3),2)
       for j in combinations(range(3),2)]
eq = [s.Poly(f,*X) for f in eq]
a = s.Matrix(centers[0])
sub = dict(zip(X,a))
assert all(f.as_expr().subs(sub)==0 for f in eq)
J = s.Matrix([[f.diff(t).as_expr().subs(sub) for t in X] for f in eq])
Q = []
for f in eq:
    row = []
    for m,c in f.terms():
        if sum(m)==2:
            i,j = [i for i,k in enumerate(m) for _ in range(k)]
            row.append((i,j,int(c)))
    Q.append(row)
tang = J.nullspace()
assert len(tang)==1
v = tang[0]*lcm(*(int(x.q) for x in tang[0]))
v /= gcd(*map(int,v))
anchor = next(i for i,t in enumerate(v) if int(t)%5)
# Independent equations over F5 give a smooth implicit graph over this anchor.
def pivmod(B,p):
    B = [[int(x)%p for x in B.row(i)] for i in range(B.rows)]
    rowids = list(range(len(B)))
    chosen = []
    for j in range(len(B[0])):
        i = len(chosen)
        k = next((k for k in range(i,len(B)) if B[k][j]),None)
        if k is None: continue
        B[i],B[k] = B[k],B[i]
        rowids[i],rowids[k] = rowids[k],rowids[i]
        inv = pow(B[i][j],-1,p)
        for k in range(i+1,len(B)):
            c = B[k][j]*inv%p
            B[k] = [(x-c*y)%p for x,y in zip(B[k],B[i])]
        chosen.append(rowids[i])
    return chosen
rows = pivmod(J,5)
assert len(rows)==d-1
B = J[rows,:].col_join(s.eye(d)[anchor,:])
Bi = B.inv()
D = lcm(*(int(x.q) for x in Bi))
assert D%5
N = [[int(z) for z in (D*Bi).row(i)] for i in range(d)]
print("Jacobian rank over Q and F5",J.rank(),len(rows),"independent rows",rows,
      "anchor",anchor,"primitive tangent",list(v),"scaling",D,flush=True)

# Expand y=a+D*sum_{k>=1} v_k t^k, with the anchor exactly linear.
# All convolutions are integer; check all original equations at every order.
depth = 76
V = [[0]*d,list(map(int,v))]
terms = sorted({(i,j) for row in Q for i,j,c in row})
JJ = J.tolist()
for k in range(2,depth+1):
    conv = {(i,j):sum(V[l][i]*V[k-l][j] for l in range(1,k)) for i,j in terms}
    b = [sum(c*conv[i,j] for i,j,c in row) for row in Q]
    rhs = [b[i] for i in rows]+[0]
    z = [-sum(c*e for c,e in zip(row,rhs)) for row in N]
    assert all(sum(int(c)*e for c,e in zip(row,z))+D*t==0 for row,t in zip(JJ,b))
    V.append(z)

def primitive(vec):
    den = lcm(*(int(t.q) for t in vec))
    v = [int(den*t) for t in vec]
    g = gcd(*v)
    return [x//g for x in v]
lin = [primitive(v) for v in s.Matrix(V[1:19]).nullspace()]
assert all(sum(b*t for b,t in zip(row,v))==0 for row in V[19:] for v in lin)
L = s.Matrix(lin) if lin else s.zeros(0,d)
rhs = L*a
print("affine hull suggested through Taylor degree",depth,"dimension",d-L.rows,
      "relations on 3u: (row, constant)",[(lin[i],rhs[i]) for i in range(L.rows)],flush=True)
if L.rows:
    print("suggested affine hull has integral u:",
          hermite_normal_form(3*L)==hermite_normal_form((3*L).row_join(rhs)),flush=True)

# Identify low-degree plane projections of the formal branch using exact
# arithmetic mod a large prime; these are diagnostics, not exclusions.
p = 1000003
def prod(f,g):
    return [sum(f[i]*g[k-i] for i in range(k+1))%p for k in range(depth+1)]
z = [[int(a[i])%p]+[(D*v[i])%p for v in V[1:]] for i in range(d)]
obs = [('c'+str(i),r) for i,r in enumerate(z)]
f = [sum(u[j] for j,g in enumerate(K) if g[i]==i) for i in E]
for name,expr in [('fixed-letter',f[2]),('pair-difference',f[0]-f[3]),
                  ('trace5',s.trace(B5)),('centralizer-sum',sum(u[o[0]] for o in O if len(o)==1))]:
    poly = s.Poly(expr,*X)
    r = [0]*(depth+1)
    for m,c in poly.terms():
        if sum(m):
            i = m.index(1)
            r = [(t+int(c)*q)%p for t,q in zip(r,z[i])]
        else: r[0]=(r[0]+int(c))%p
    obs.append((name,r))
from sympy.polys.matrices import DomainMatrix
from sympy import GF
def rankmod(cols):
    return DomainMatrix.from_list(cols,GF(p)).rank()
one = [1]+[0]*depth
base = obs[anchor][1]
power = [one]
for k in range(8): power.append(prod(power[-1],base))
for name,r in obs:
    rr = [one]
    for k in range(8): rr.append(prod(rr[-1],r))
    for deg in range(1,9):
        mons = [(i,j) for j in range(deg+1) for i in range(deg-j+1)]
        cols = [prod(power[i],rr[j]) for i,j in mons]
        if rankmod(cols)<len(cols):
            print("anchor vs",name,"first relation total degree",deg,flush=True)
            break
    else: print("anchor vs",name,"no relation through degree 8",flush=True)
```
