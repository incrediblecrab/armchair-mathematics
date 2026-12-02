```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from math import lcm, prod
import numpy as np

E = np.eye(8, dtype=np.int64)
a,b,c,d,e,f,g,h = E
def hexagon(a,b):
    return [a,a+b,b,-a,-a-b,-b]
A = np.array(hexagon(a,b)+hexagon(c,d)+[e,f,-2*a-2*b-e-f,
             g+h,-g+h,-g-h,g-h,h,-g,-h,g,0*a])
hd = [(i,j) for i,j in product((-1,0,1), repeat=2) if (i or j) and abs(i+j)<=1]
H = np.array([[i,j,k,m,x,y,z,t]
              for (i,j),(k,m),(z,t) in product(hd,hd,[(1,0),(-1,0),(0,1),(0,-1)])
              for x,y in [(1,1),(1,-2-2*(i+j)),(-2-2*(i+j),1)]],dtype=np.int64)
U = np.array([u for u in product((-1,0,1),repeat=8) if any(u)],dtype=np.int64)
W = np.array([s*r for r in list(E)+[E[i]-E[j] for i,j in combinations(range(8),2)]
              for s in (1,-1)],dtype=np.int64)
def tup(x): return tuple(map(int,x))

box = np.array(list(product(*(range(int(lo),int(hi)+1)
                    for lo,hi in zip(A.min(axis=0), A.max(axis=0))))))
assert set(map(tup,box[np.all(box@H.T<=1,axis=1)]))==set(map(tup,A))
print("exact base lattice configuration:",len(A),"points",flush=True)

def bends(B,K,facets):
    slack = 1-K@B.T
    assert slack.min()==0
    inc = [int.from_bytes(row.tobytes(),'little') for row in
           np.packbits(slack.T==0,axis=1,bitorder="little")]
    V = [i for i,p in enumerate(inc) if not any(j!=i and p&q==p for j,q in enumerate(inc))]
    edges = [(i,j) for i,j in combinations(V,2) if
             all(k in (i,j) or inc[k]&(inc[i]&inc[j])!=(inc[i]&inc[j]) for k in V)]
    heights = U@B.T
    ok = np.ones(len(U),dtype=bool)
    for i,j in edges:
        if np.gcd.reduce(abs(B[i]-B[j]))==1: ok &= heights[:,i]*heights[:,j]>=0
    KW = K@W.T
    for us in np.flatnonzero(ok):
        u,z = U[us],heights[us]
        if any(np.any((z[i]*B[j]-z[j]*B[i])%(z[i]-z[j]))
               for i,j in edges if z[i]*z[j]<0): continue
        pos,neg = z>0,z<0
        L = lcm(*(abs(int(k)) for k in z if k))
        bound = (slack[:,pos]*(L//z[pos])).min(axis=1)+(slack[:,neg]*(L//(-z[neg]))).min(axis=1)
        for k in np.flatnonzero((W@u==0)&np.all(KW*L<=bound[:,None],axis=0)):
            C = B+np.maximum(0,z)[:,None]*W[k]
            J = None
            if facets:
                left,right = (slack[:,neg]==0).any(axis=1),(slack[:,pos]==0).any(axis=1)
                J = np.unique(np.vstack((K[left],K[right]-KW[right,k,None]*u)),axis=0)
            yield (tup(u),tup(W[k])),C,J

triples = list(combinations_with_replacement(range(len(A)),3))
idx = {p:i for i,p in enumerate(triples)}
target,alt,third = (12,13,14),(4,4,23),(3,4,5)
i,j,k = np.array(triples).T
masks = [sum(1<<p for p in set(row)) for row in triples]
stats = [Counter(),Counter()]
examples = [{},{}]
v_side_types = [Counter(),Counter()]

def inspect(B,depth,key):
    D = B-B.min(axis=0)
    bases = tup(3*D.max(axis=0)+1)
    assert prod(bases)<2**62
    weight = D@np.array([prod(bases[:q]) for q in range(8)],dtype=np.int64)
    sums = weight[i]+weight[j]+weight[k]
    ids = list(map(int,np.flatnonzero(sums==sums[idx[target]])))
    # Components in this exact multidegree, not just the presence of a relation.
    remaining = set(ids)
    comps = []
    while remaining:
        q = min(remaining)
        support = masks[q]
        while True:
            new = support
            for z in remaining:
                if masks[z]&support: new |= masks[z]
            if new==support: break
            support = new
        comp = tuple(sorted(z for z in remaining if masks[z]&support))
        comps.append(comp)
        remaining.difference_update(comp)
    tc = next(C for C in comps if idx[target] in C)
    ac = next((C for C in comps if idx[alt] in C),())
    vpart = tuple(z for z in ids if 14 in triples[z])
    pattern = (len(ids),tuple(sorted(map(len,comps))),len(tc),len(ac),
               tc!=ac and bool(ac),idx[third] in ac,tc==vpart)
    stats[depth][pattern] += 1
    if pattern not in examples[depth]:
        examples[depth][pattern] = (key,tup(B[list(target)].sum(axis=0)),
                                     [[triples[z] for z in C] for C in comps])
    v_side_types[depth][tuple(triples[z] for z in tc)] += 1

for key,B,K in bends(A,H,True):
    inspect(B,0,key)
    for key2,C,_ in bends(B,K,False):
        inspect(C,1,(key,key2))
for depth in range(2):
    print("depth",depth+1,"total",sum(stats[depth].values()),
          "histogram (fiber size, component sizes, target and alternate component sizes,"
          " separated, third in alternate, target component exactly v-containing):",
          dict(stats[depth]),flush=True)
    print("most common target components:",v_side_types[depth].most_common(15),flush=True)
    for pattern,ex in list(examples[depth].items())[:12]:
        print("representative",pattern,ex,flush=True)
```
