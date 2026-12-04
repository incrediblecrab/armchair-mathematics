```python
from itertools import combinations, product
from math import comb
from collections import Counter
import sympy as S

t = S.symbols("t")
def poly(x):
    return S.Poly(x, t, domain=S.ZZ)
def coeffs(p):
    return [int(p.nth(i)) for i in range(p.degree()+1)]
def bracket(h):
    return poly(sum(t**i for i in range(h)))
def det3(x,y,z):
    return (x[0]*(y[1]*z[2]-y[2]*z[1])
            -x[1]*(y[0]*z[2]-y[2]*z[0])
            +x[2]*(y[0]*z[1]-y[1]*z[0]))
def box(rays, height_index=1):
    x,y,z = rays
    D = det3(x,y,z)
    sign = 1 if D>0 else -1
    def numer(p):
        return [sign*n for n in (det3(p,y,z),det3(x,p,z),det3(x,y,p))]
    perturb = numer((1,2,1009))
    assert all(perturb)
    bounds = [range(sum(min(0,r[j]) for r in rays),
                    1+sum(max(0,r[j]) for r in rays)) for j in range(3)]
    pts = []
    for p in product(*bounds):
        if p[2]%height_index: continue
        if all((0<=n<abs(D) if s>0 else 0<n<=abs(D))
               for n,s in zip(numer(p),perturb)):
            pts.append(p)
    assert len(pts)*height_index == abs(D)
    return pts,poly(sum(t**p[2] for p in pts))

# Central triangle: independent cyclic simplex fibres at the six base vertices.
# In fixed-lattice coordinates the rows below are orbit SUMS, not primitive
# points forced to height one. Extra moving module: two primitive Phi_12 blocks.
v = [(1,0),(0,1),(-1,-1)]
inner = [(2*x,2*y,4) for x,y in v]
outer = [(3*x,3*y,2) for x,y in v]
tris = [inner]
for i in range(3):
    j=(i+1)%3
    tris += [[inner[i],outer[i],outer[j]], [inner[i],inner[j],outer[j]]]
phi = poly(1-t**2+t**4)
mov4 = bracket(4)**3 * bracket(2)**3 * poly(1+t**2)**4
H4 = poly(0)
for i,T in enumerate(tris):
    pts,B = box(T)
    part = B*mov4.exquo(bracket(T[0][2])*bracket(T[1][2])*bracket(T[2][2]))
    if i==0:
        central = part
        fixed = poly(sum(t**z for x,y,z in pts if x==y==0))
        print("CENTRAL triangle box:", coeffs(B), "b-fixed:", coeffs(fixed))
    H4 += part
H12 = bracket(3)*poly(1+t**3+t**6+t**9)*poly(1+t**3)*phi**2
assert H12 == fixed*poly(1+t**3)*phi**2
print("CENTRAL pooled carrier:", coeffs(central+2*H12))
print("CENTRAL exterior H4:", coeffs(H4-central))
assert min(coeffs(central+2*H12))>=0 and min(coeffs(H4-central))>=0

# Central vertex: B is the hexagon with consecutive rim vertices below, Q is
# the octahedron conv(+-e_j) in the affine odd-coordinate-sum lattice.
# Triangulate B by its six sectors, coloured (centre,even rim,odd rim)=(0,1,2).
# Certify a sign-invariant triangulation of each Delta_2 x Q compatible on
# shared faces, using heights h_ij independent of the sign of e_j.
h = [[0,1,2],[4,0,8],[16,32,0]]
eqs = []
for i,j in product(range(3),repeat=2):
    row=[0]*6; row[i]=row[3+j]=1
    eqs.append((row,h[i][j]))
for j in range(3):
    row=[0]*6; row[3+j]=1
    eqs.append((row,0))
solutions=set()
for I in combinations(range(12),6):
    A=S.Matrix([eqs[i][0] for i in I])
    if not A.det(): continue
    z=tuple(A.inv()*S.Matrix([eqs[i][1] for i in I]))
    if min(z[3:])>=0 and all(z[i]+z[3+j]<=h[i][j]
                             for i,j in product(range(3),repeat=2)):
        solutions.add(z)
facets={}
for z in solutions:
    tight=[(i,j) for i,j in product(range(3),repeat=2) if z[i]+z[3+j]==h[i][j]]
    for signs in product([-1,1],repeat=3):
        F=tuple(sorted((i,j,s) for i,j in tight
                       for s in ((-1,1) if z[3+j]==0 else (signs[j],))))
        C=S.Matrix([[int(k==i) for k in range(3)]+[s*int(k==j) for k in range(3)]
                    for i,j,s in F])
        if C.rank()<6: continue
        assert len(F)==6
        facets[F]=abs(int(C.det()))
assert sum(facets.values())==80
assert all(tuple(sorted((i,j,-s) for i,j,s in F)) in facets for F in facets)
print("VERTEX Delta x Q lower facets, volume histogram in ambient Z^5:",
      len(facets),sorted(Counter(facets.values()).items()))

rim=[(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]
sector=[]
for i in range(6):
    x,y=rim[i]; X,Y=rim[(i+1)%6]
    _,B=box([(0,0,2),(2*x,2*y,2),(2*X,2*Y,2)],height_index=2)
    sector.append(B)
print("VERTEX sector box polynomials in the two b-triples:",
      [[coeffs(sector[i]) for i in I] for I in [(0,2,4),(1,3,5)]])

# P = B x Q x (12 R) x (12 R); R is the 4D free sum of two unit hexagons.
# On R let g(x,y)=(y,Ux), U the 60-degree hexagon rotation. On B use U^2,
# on Q negation. On each R every nonidentity power fixes just the origin.
# Barycentric boundary vertices of 12 R are integral (faces have 1..4 vertices).
# Cone its boundary flags to 0; in product cells pull all vertex orbits with
# nonzero R coordinate first. Each orbit meets a cell at most once (flag ranks
# distinguish boundary vertices, and nonzero points have trivial stabilizer).
# Repeat for the second R. This leaves precisely the base simplices unpulled.
def choose(n,k): return comb(n,k) if n>=k else 0
def countQ(m):
    return sum(c*choose(m-i+3,3) for i,c in enumerate([1,2,1]))
def countR(m):
    return sum(c*choose(m-i+4,4) for i,c in enumerate([1,8,18,8,1]))
orders=(1,2,3,4,6,12)
traces={}
for q,e in zip(orders,(0,6,4,3,2,1)):
    detB=poly((1-t)**2 if e%3==0 else 1+t+t**2)
    detQ=poly((1-t)**3 if e%2==0 else (1+t)**3)
    f=poly(1-t if q==1 else S.cyclotomic_poly(q,t))
    D=poly(1-t)*detB*detQ*f**(8//f.degree())
    L=[(3*m*m+3*m+1 if e%3==0 else 1)
       *(countQ(m) if e%2==0 else int(m%2==0))
       *(countR(12*m)**2 if q==1 else 1) for m in range(25)]
    a=[sum(int(D.nth(i))*L[m-i] for i in range(min(m,D.degree())+1))
       for m in range(len(L))]
    assert not any(a[14:])
    traces[q]=a[:14]
assert traces[4] == [int((sum(sector,poly(0))*poly(1+t**2)**4).nth(i)) for i in range(14)]
pooled=[x+2*y for x,y in zip(traces[4],traces[12])]
print("VERTEX H4 + 2H12:",pooled)
print("VERTEX fixed counts at m=0..3, identity:",
      [(3*m*m+3*m+1)*countQ(m)*countR(12*m)**2 for m in range(4)])
weights=(1,1,2,2,2,4)
for m,p in enumerate(pooled):
    if p<0:
        row=[traces[q][m] for q in orders]
        print("FAILED pooled degree",m,"all order traces",row,
              "group sum",sum(x*w for x,w in zip(row,weights)))
avg=[sum(w*traces[q][m] for q,w in zip(orders,weights)) for m in range(14)]
assert all(x%12==0 for x in avg)
print("Full trivial multiplicities:",[x//12 for x in avg])
```
