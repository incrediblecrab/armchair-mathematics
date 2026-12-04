```python
from itertools import combinations, permutations, product
from collections import Counter
import sympy as sp
import numpy as np

def v(i):
    return np.array([(i >> j) & 1 for j in range(6)], dtype=np.int64)

per = [np.arange(6), np.array([1,0,3,2,4,5]), np.array([2,3,0,1,5,4])]
per.append(per[1][per[2]])
a,b,c = map(v,(3,22,25))
R,U = b-b[per[3]], a-a[per[2]]
T = sp.Matrix(np.column_stack([v(5),a,b,c,R,U]))
def ia(z):
    assert all(x.is_Integer for x in z)
    return np.array(z.tolist(),dtype=np.int64)

G = [ia(T.inv()*T.extract(list(map(int,j)),list(range(6)))) for j in per]
P,labels = [],[]
for name,y in [('0',v(0)),('a',a),('d',v(5)),('f',v(15)),('b',b),('e',b+a),('c+',b+c)]:
    for j,s in enumerate(per):
        z = tuple(y[s])
        if z not in P:
            P.append(z)
            labels.append(name+str(j))
perm = [[P.index(tuple(np.array(z)[s])) for z in P] for s in per]
V = ia(T.inv()*sp.Matrix(P).T).T
ix = np.array(list(combinations(range(len(V)),6)))
X = V[ix[:,1:]]-V[ix[:,0,None]]
def det5(Z):
    out = np.zeros(len(Z),dtype=np.int64)
    for s in permutations(range(5)):
        sign = (-1)**sum(s[i]>s[j] for i,j in combinations(range(5),2))
        out += sign*np.prod(Z[:,np.arange(5),s],axis=1)
    return out
A = np.column_stack([(-1)**j*det5(np.delete(X,j,axis=2)) for j in range(6)])
k = (A*V[ix[:,0]]).sum(1)
E = A@V.T-k[:,None]
pos,neg = (E<=0).all(1),(E>=0).all(1)
use = pos^neg
C = np.column_stack([A,k])[use]*np.where(pos[use],1,-1)[:,None]
C //= np.gcd.reduce(abs(C),axis=1)[:,None]
C = np.unique(C,axis=0)
A,k = C[:,:6],C[:,6]

def mask(z):
    return sum(1<<int(i) for i in np.flatnonzero(z))
fm = [mask(z) for z in (V@A.T==k).T]
full = (1<<len(V))-1
faces = {full}
for f in fm:
    faces |= {s&f for s in faces}
lpts = np.array(list(product(*(range(int(l),int(h)+1) for l,h in zip(V.min(0),V.max(0))))))
lpts = lpts[(lpts@A.T<=k).all(1)]
fixed = np.stack([(lpts@M.T==lpts).all(1) for M in G],axis=1)
values = lpts@A.T
census,failures = Counter(),[]
for s in sorted(faces):
    ids = [i for i in range(len(V)) if (s>>i)&1]
    if len(ids)<3:
        continue
    orbit = [sum(1<<pi[i] for i in ids) for pi in perm]
    if min(orbit)!=s:
        continue
    dim = sp.Matrix(V[ids]-V[ids[0]]).rank()
    if dim<2:
        continue
    stab = tuple(j for j in range(4) if orbit[j]==s)
    js = [i for i,f in enumerate(fm) if s&f==s]
    onface = (values[:,js]==k[js]).all(1)
    ok = np.any(onface & fixed[:,stab].all(1))
    census[(int(dim),ok)] += 1
    if ok:
        continue
    failures.append(s)
    normal = C[js].sum(0)
    normal //= np.gcd.reduce(abs(normal))
    print("unwitnessed representative:",[labels[i] for i in ids],"orbit size",len(set(orbit)),
          "stab",stab,"dim",dim,"exposing <= (normal,k)",normal.tolist(),
          "vertices in T",V[ids].tolist(),"lattice points",lpts[onface].tolist())
    for i in ids:
        orb = sorted(set(perm[j][i] for j in stab))
        if i!=min(orb):
            continue
        su,n = V[orb].sum(0),len(orb)
        print("  orbit", [labels[z] for z in orb],"barycenter numerator",su.tolist(),"over",n,
              "integral after projection at (p,q) mod 2",
              [(p,q) for p,q in [(1,0),(1,1),(0,1)]
               if not np.any(su[:4]%n) and (-q*su[4]+p*su[5])%n==0])
print("upstairs nonedge face-orbit census (dim,has witness):",sorted(census.items()),
      "total",sum(census.values()),"unwitnessed orbits",len(failures),flush=True)
```
