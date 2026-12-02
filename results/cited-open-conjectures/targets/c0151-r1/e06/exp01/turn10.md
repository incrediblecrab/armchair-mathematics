```python
from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import gcd, lcm
import sympy as S

# Seek a finite replacement for the degree-7 uniform-thinning limit.
# Fiber vertices are F_p^2. Two vertices are related when their nonzero
# difference lies on one of k lines through 0; optionally include 0.
# The simple graph tested is the product of this relation with K3.
y = S.symbols("y")
H = [(1+y)**2/9] + [(1+y)**2*(y-2)*y**j for j in range(3)]
fc = [[F(S.expand(y*y*h).coeff(y,i)) for i in range(8)] for h in H]
def row_from_m(m):
    return [4*int(i==0)-sum(a*b for a,b in zip(c,m)) for i,c in enumerate(fc)]
def primitive(row):
    d=lcm(*(q.denominator for q in row))
    z=[int(q*d) for q in row]
    g=abs(reduce(gcd,z))
    return [x//g for x in z] if g else z
base = [primitive([F(h.subs(y,0))-int(i==0) for i,h in enumerate(H)]),
        primitive([F(-h.diff(y).subs(y,2)) for h in H]),
        primitive(row_from_m([F(3,2)**i*(1+(-1)**i) for i in range(8)]))]
D=S.Matrix([r[1:] for r in base]).T
inv=D.inv()
def obstruction(r):
    w=list(-inv*S.Matrix(r[1:]))+[S.Integer(1)]
    if min(w)<=0: return
    w=primitive(list(map(F,w)))
    v=[sum(l*b for l,b in zip(w,col)) for col in zip(*base,r)]
    assert v[1:]==[0,0,0]
    if v[0]<0: return w,v[0]
def screen(name,N,spec):
    # spec lists the three (integer eigenvalue, multiplicity) pairs of
    # the symmetric fiber relation; tensor with eigenvalues 2,-1,-1.
    m=[F((2**i+2*(-1)**i)*sum(mult*e**i for e,mult in spec),N**i) for i in range(8)]
    r=primitive(row_from_m(m))
    cert=obstruction(r)
    if not cert: return
    w,c=cert
    rawp=sum(mult*max(0,t*e)**2*m for e,mult in spec for t,m in [(2,1),(-1,2)])
    assert rawp<=4*N*N
    return (3*N,len(str(r))+len(str(w)),name,spec,r,w,c,rawp)

found=[]
for p in S.primerange(2,54):
    p=int(p)
    for k,b in product(range(1,p+2),range(2)):
        spec=[(k*(p-1)+b,1),(p-k+b,k*(p-1)),(b-k,(p+1-k)*(p-1))]
        z=screen(('lines',p,k,b),p*p,spec)
        if z: found.append(z)

# Also try very small integer-spectrum relation matrices: complements of
# simple regular graphs, with or without the identity. Search graph atlas
# orders <=7 and several familiar named regular graphs. Newton traces avoid
# requiring integral spectra for the search; only keep integral examples.
import networkx as nx
def check_fiber(name,B):
    N=B.rows
    ev=B.eigenvals()
    if not all(z.is_Integer for z in ev): return
    spec=[(int(z),int(m)) for z,m in ev.items()]
    z=screen(name,N,spec)
    if z: found.append(z)
for name,G in [('C6',nx.cycle_graph(6)),('cube',nx.cubical_graph()),
               ('Petersen',nx.petersen_graph()),('Heawood',nx.heawood_graph()),
               ('octahedron',nx.octahedral_graph()),('K3xK3',nx.tensor_product(nx.complete_graph(3),nx.complete_graph(3)))]:
    A=S.Matrix(nx.to_numpy_array(G,dtype=int))
    for b in (0,1):
        check_fiber(('complement',name,b),S.ones(len(G))-A-b*S.eye(len(G)))

print("primitive necessary rows H(0)-1, -H'(2), budget(K2):",base)
print("finite degree-7 obstructions:",len(found))
if found:
    for label,z in [('fewest vertices',min(found)),('shortest integers',min(found,key=lambda z:z[1]))]:
        n,_,name,spec,r,w,c,P=z
        print(label,':',name,'n',n,'fiber spectrum',spec,'primitive budget row',r,
              'multipliers',w,'weighted row',[c,0,0,0],'actual s+',P,'4n^2/9',4*n*n//9)
```

