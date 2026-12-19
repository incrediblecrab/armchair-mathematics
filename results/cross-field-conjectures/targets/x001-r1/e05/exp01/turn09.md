```python
from itertools import combinations, product, islice
from collections import Counter
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

# Independently enumerate the chamber rays, without using the seven types.
signs = np.array([(1,)+s for s in product((-1,1), repeat=5)], dtype=np.int64)
subsets = [list(combinations(range(6), k)) for k in range(6)]
raw = set()
examined = independent = 0
it = combinations(range(32), 5)
while batch := list(islice(it, 4096)):
    rows = signs[np.array(batch)]
    minors = {(j,): rows[:,0,j] for j in range(6)}
    for k in range(2, 6):
        minors = {J: sum((-1)**(k-1+j)*rows[:,k-1,c]*minors[J[:j]+J[j+1:]]
                         for j,c in enumerate(J)) for J in subsets[k]}
    normals = np.column_stack([(-1)**j*minors[tuple(i for i in range(6) if i!=j)]
                               for j in range(6)])
    assert not np.any(np.einsum("bij,bj->bi",rows,normals))
    gcd = np.gcd.reduce(abs(normals), axis=1)
    examined += len(batch)
    independent += int(np.count_nonzero(gcd))
    normals = normals[gcd!=0]//gcd[gcd!=0,None]
    normals *= np.sign(normals[np.arange(len(normals)),(normals!=0).argmax(axis=1)])[:,None]
    raw.update(map(tuple,np.unique(normals,axis=0).tolist()))
print("5-hyperplane subsets, independent subsets, primitive rays:",examined,independent,len(raw))
print("type multiplicities:",sorted(Counter(tuple(sorted(map(abs,h))) for h in raw).items()))

tail = list(product((-1,1),repeat=2))
def canon(h):
    return h if next(x for x in h if x)>0 else tuple(-x for x in h)
def orb(h):
    return {canon((h[0], y*h[1], *(h[2+tail.index((i*y,j*z))] for i,j in tail))) for y,z in tail}

R = sorted(raw)
H = np.array(R, dtype=np.int64)
S = sorted({min(orb(tuple(s))) for s in signs.tolist()})
nodes = np.array([[42,1,24,2,263,2,28,80,57,1],
                  [15,0,0,2,192,0,68,38,150,35],
                  [12,0,9,3,0,0,25,68,178,205]],dtype=np.int64)
assert (len(R),len(S))==(3254,10) and np.all(nodes.sum(axis=1)==500)
# Expand into individual Alice signs; use common denominator 2000.
indiv = np.array([[int(m[S.index(min(orb(tuple(s))))])*4//len(orb(tuple(s)))
                   for s in signs.tolist()] for m in nodes],dtype=np.int64)
assert np.all(indiv.sum(axis=1)==2000)
proj = abs(H@signs.T)@indiv.T
P,Q,T = (H[:,2:].sum(axis=1), H[:,2:]@np.array([i for i,j in tail]),
         H[:,2:]@np.array([j for i,j in tail]))
I,J = H[:,:2].T
poly = np.column_stack((400*I**2+225*J**2+225*T**2,
                        640*I*P+270*J*Q,256*P**2+81*Q**2-225*T**2))
positive = None
touch = Counter()
for h,(A,B,C),v in zip(R,poly.tolist(),proj.tolist()):
    for k in range(2):
        x,y=v[k],v[k+1]-v[k]
        # Multiply the squared gap by 625*(2*2000)^2, with local coordinate u=2*l-k.
        c0=2500*x*x-2000**2*(4*A+2*k*B+k*k*C)
        c1=5000*x*y-2000**2*(2*B+2*k*C)
        c2=2500*y*y-2000**2*C
        val=min(F(c0),F(c0+c1+c2))
        if c2>0 and -2*c2<c1<0:
            val=min(val,F(c0)-F(c1*c1,4*c2))
        assert val>=0
        if not val:
            touch["identically zero" if c0==c1==c2==0 else
                  "left endpoint" if c0==0 else "right endpoint" if c0+c1+c2==0 else "interior"]+=1
        else:
            gap=val/(625*4000**2)
            positive=gap if positive is None else min(positive,gap)
print("independent matched-slice replay on all 3254 rays:",dict(touch),"least positive interval minimum",positive)

# Test whether all ten optimized orbit vertices are intrinsically safe, even
# for nonsymmetric U,V. Try to write each expanded M as a convex combination
# of embedded CHSH matrices (entries +/-1/2 in one frustrated rectangle).
Z=(0,0,1,-1,1,-1); Y=(0,0,1,1,-1,-1); X=(0,0,1,1,1,1)
half,quarter=F(1,2),F(1,4)
vertices=[
    [(Z,quarter),(Y,quarter)],
    [((1,0,-1,0,0,0),half),((1,0,0,0,0,1),half)],
    [(Z,quarter),(X,quarter)],
    [((1,-1,0,0,0,0),F(1))],
    [((0,1,-1,0,0,0),half),((0,1,0,0,-1,0),half)],
    [((0,0,0,0,1,1),half),(Z,quarter)],
    [((0,0,0,1,-1,0),half),(X,quarter)],
    [((0,0,0,0,1,-1),half),(Y,quarter)],
    [((0,0,0,1,0,1),half),(Y,quarter)],
    [((0,0,0,1,0,-1),half),((0,0,0,1,0,1),half)]]
for idx,vertex in enumerate(vertices,1):
    columns=[tuple(z*w/len(orb(rep)) for z in col) for rep,w in vertex for col in sorted(orb(rep))]
    M=np.array(columns,dtype=object).T
    n,m=M.shape
    scores=abs(signs@M).sum(axis=1)
    assert max(scores)==1
    atoms=[]; rects=[]
    for i,j in combinations(range(n),2):
        for k,l in combinations(range(m),2):
            pos=[(i,k),(i,l),(j,k),(j,l)]
            vals=[M[a,b] for a,b in pos]
            if np.prod(vals)>=0:
                continue
            atom=np.zeros((n,m),dtype=int)
            for (a,b),v in zip(pos,vals):
                atom[a,b]=1 if v>0 else -1
            atoms.append(atom.ravel());rects.append((i,j,k,l))
    cols=np.array(atoms,dtype=np.int64).T
    res=linprog(np.zeros(len(atoms)),A_eq=cols,b_eq=np.array(2*M.ravel(),float),
                bounds=(0,None),method="highs-ds")
    assert res.success,res.message
    weights=[F(float(x)).limit_denominator(10**5) for x in res.x]
    assert min(weights)>=0 and sum(weights)==1 and np.array_equal(cols@np.array(weights,dtype=object),2*M.ravel())
    print("vertex",idx,"Bob columns",m,"32 classical scores",dict(Counter(scores)),
          "exact CHSH weights",[str(w) for w in weights if w])
```
