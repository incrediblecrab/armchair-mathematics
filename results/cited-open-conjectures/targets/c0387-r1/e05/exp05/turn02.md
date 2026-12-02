```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter, defaultdict
from math import lcm, prod
import numpy as np

E = np.eye(8, dtype=np.int64)
a,b,c,d,e,f,g,h = E
def hexagon(a,b):
    return [a,a+b,b,-a,-a-b,-b]
A = np.array(hexagon(a,b)+hexagon(c,d)+[e,f,-2*a-2*b-e-f,
             g+h,-g+h,-g-h,g-h,h,-g,-h,g,0*a])
def tup(x): return tuple(map(int,x))
hd = [(i,j) for i,j in product((-1,0,1), repeat=2) if (i or j) and abs(i+j)<=1]
H = np.array([[i,j,k,m,x,y,z,t]
              for (i,j),(k,m),(z,t) in product(hd,hd,[(1,0),(-1,0),(0,1),(0,-1)])
              for x,y in [(1,1),(1,-2-2*(i+j)),(-2-2*(i+j),1)]],dtype=np.int64)
U = np.array([u for u in product((-1,0,1),repeat=8) if any(u)],dtype=np.int64)
W = np.array([s*r for r in list(E)+[E[i]-E[j] for i,j in combinations(range(8),2)]
              for s in (1,-1)],dtype=np.int64)

def geometry(B,K):
    S = 1-B@K.T
    assert S.min()==0
    inc = [int.from_bytes(row.tobytes(),'little')
           for row in np.packbits(S==0,axis=1,bitorder="little")]
    V = [i for i,p in enumerate(inc)
         if not any(j!=i and p&q==p for j,q in enumerate(inc))]
    ed = [(i,j) for i,j in combinations(V,2) if
          all(k==i or k==j or inc[k]&(inc[i]&inc[j])!=(inc[i]&inc[j]) for k in V)]
    return ed,[(i,j) for i,j in ed if np.gcd.reduce(abs(B[i]-B[j]))==1]

def bends(B,K,need_facets):
    ed,primitive = geometry(B,K)
    zall = U@B.T
    okwall = np.ones(len(U),dtype=bool)
    for i,j in primitive: okwall &= zall[:,i]*zall[:,j]>=0
    slack = 1-K@B.T
    KW = K@W.T
    for iu in np.flatnonzero(okwall):
        u,z = U[iu],zall[iu]
        if any(np.any((z[i]*B[j]-z[j]*B[i])%(z[i]-z[j])) for i,j in ed if z[i]*z[j]<0):
            continue
        wi = np.flatnonzero(W@u==0)
        pos,neg = z>0,z<0
        L = lcm(*(abs(int(k)) for k in z if k))
        bound = (slack[:,pos]*(L//z[pos])).min(axis=1)+(slack[:,neg]*(L//(-z[neg]))).min(axis=1)
        for k in wi[np.all(KW[:,wi]*L<=bound[:,None],axis=0)]:
            C = B+np.maximum(0,z)[:,None]*W[k]
            J = None
            if need_facets:
                left,right = (slack[:,neg]==0).any(axis=1),(slack[:,pos]==0).any(axis=1)
                J = np.unique(np.vstack((K[left],K[right]-KW[right,k,None]*u)),axis=0)
            yield (tup(u),tup(W[k])),C,J,z

n = len(A)
pairs = np.array(list(combinations_with_replacement(range(n),2)))
tri = np.array(list(combinations_with_replacement(range(n),3)))
pair_id = np.zeros((n,n),dtype=int)
i,j = pairs.T
pair_id[i,j] = pair_id[j,i] = np.arange(len(pairs))
i,j,k = tri.T
sub = np.stack((pair_id[i,j],pair_id[i,k],pair_id[j,k]),axis=1)
target = (12,13,14)
alternative = (4,4,23)
target_i = next(i for i,row in enumerate(tri) if tup(row)==target)
alt_i = next(i for i,row in enumerate(tri) if tup(row)==alternative)
mask3 = [sum(1<<int(i) for i in set(row)) for row in tri]
cliques = []
for i,j in product(range(6),repeat=2):
    C = tuple(sorted([i,(i+1)%6,6+j,6+(j+1)%6,12,13,14]))
    import sympy as sp
    idx = abs(int(sp.Matrix(A[list(C[1:]),:6]-A[C[0],:6]).det()))
    if idx>1:
        cliques.append((list(C),[pair_id[i,j] for i,j in combinations(C,2)],idx))

def code(B):
    # Injective mixed-radix encoding for coordinate sums of three shifted points.
    B = B-B.min(axis=0)
    bases = tup(3*B.max(axis=0)+1)
    assert prod(bases)<2**62
    return B@np.array([prod(bases[:i]) for i in range(8)],dtype=np.int64)

def obstruction(B,z1,z2=None):
    vals = code(B)
    sums2 = vals[pairs].sum(axis=1)
    _,inv,counts = np.unique(sums2,return_inverse=True,return_counts=True)
    forced = counts[inv]==1
    # Degree-three monomials are adjacent by a quadratic exchange iff
    # they have equal point sum and a common variable. An isolated triple
    # in a nonsingleton fiber rules out even generation by quadrics.
    sums3 = vals[tri].sum(axis=1)
    if sums3[target_i]==sums3[alt_i] and forced[sub[target_i]].all():
        return "named isolated cubic",(target,alternative)
    _,inv3,counts3 = np.unique(sums3,return_inverse=True,return_counts=True)
    hits = np.flatnonzero(forced[sub].all(axis=1) & (counts3[inv3]>1))
    if len(hits):
        i = hits[0]
        j = next(j for j in np.flatnonzero(inv3==inv3[i]) if j!=i)
        return "other isolated cubic",(tup(tri[i]),tup(tri[j]))
    groups = defaultdict(list)
    for i in np.flatnonzero(counts3[inv3]>1):
        groups[inv3[i]].append(i)
    for ids in groups.values():
        reached = mask3[ids[0]]
        while True:
            new = reached
            for i in ids:
                if mask3[i]&new: new |= mask3[i]
            if new==reached: break
            reached = new
        if any(not (mask3[i]&reached) for i in ids):
            return "disconnected cubic",tuple(tup(tri[i]) for i in ids)
    # A unique unordered pair sum forces its edge in every regular
    # unimodular flag triangulation, whether or not it is a polytope edge.
    for C,pids,idx in cliques:
        if forced[pids].all() and all(z[C].min()>=0 or z[C].max()<=0
                                     for z in (z1,z2) if z is not None):
            return "unique-pair clique",(tuple(C),idx)
    return "unresolved",()

def cert(B,ids):
    return [(tup(B[i]+B[j]),[tup(p) for p in pairs
                              if np.array_equal(B[p[0]]+B[p[1]],B[i]+B[j])])
            for i,j in combinations(ids,2)]

first = list(bends(A,H,True))
s1,s2 = Counter(),Counter()
examples1,examples2 = {},{}
by_parent = Counter()
for key,B,K,z1 in first:
    res,wit = obstruction(B,z1)
    s1[res] += 1
    if res not in examples1: examples1[res] = (key,wit)
    for key2,C,_,z2 in bends(B,K,False):
        res2,wit2 = obstruction(C,z1,z2)
        s2[res2] += 1
        by_parent[(res,res2)] += 1
        if res2 not in examples2: examples2[res2] = (key,key2,wit2)
    if key==((0,0,0,0,0,0,-1,-1),(0,0,0,0,1,0,0,0)):
        v3 = B[list(target)].sum(axis=0)
        print("first geometric survivor:",key,"triple sum",tup(v3),
              "entire fiber",[tup(x) for x in tri if np.array_equal(B[x].sum(axis=0),v3)],
              "all pair fibers",cert(B,target),flush=True)
print("one bend",dict(s1),"examples",examples1, flush=True)
print("two bends",dict(s2),"by first-stage result",dict(by_parent),
      "examples",examples2,flush=True)
```
