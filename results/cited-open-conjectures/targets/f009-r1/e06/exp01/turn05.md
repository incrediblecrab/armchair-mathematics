```python
from itertools import product, combinations, permutations
from collections import Counter
import numpy as np

# Doubled coordinates; h flips the last q coordinates, k flips the first two.
def det_batch(A):
    n = A.shape[-1]
    result = np.zeros(A.shape[0], dtype=np.int64)
    for p in permutations(range(n)):
        odd = sum(p[i] > p[j] for i in range(n) for j in range(i+1,n)) % 2
        result += (-1 if odd else 1)*A[:,range(n),p].prod(axis=1)
    return result

def facets(V):
    d = V.shape[1]
    U = V[np.array(list(combinations(range(len(V)),d)))]
    E = U[:,1:]-U[:,:1]
    N = np.column_stack([(-1)**i*det_batch(np.delete(E,i,axis=2)) for i in range(d)])
    c = (U[:,0]*N).sum(axis=1)
    N = N*np.sign(c)[:,None]
    c = abs(c)
    ok = (c>0) & (V@N.T<=c).all(axis=0)
    H = np.column_stack((N[ok],c[ok]))
    return np.unique(H//np.gcd.reduce(abs(H),axis=1)[:,None],axis=0)

def bits(indices):
    return sum(1<<int(i) for i in indices)

def audit(K,r,detail=False):
    q = len(K[0][1])
    d = q+2
    V = np.array(sorted({tuple(s*x for x in a)+tuple(t*y for y in b)
                         for a,b in K for s,t in product((1,-1),repeat=2)}),dtype=np.int64)
    H = facets(V)
    eq = V@H[:,:d].T==H[:,d]
    masks = [bits(np.flatnonzero(col)) for col in eq.T]
    top = (1<<len(V))-1
    faces = {top}
    for mask in masks:
        faces |= {f&mask for f in faces}
    dim = {0:-1}
    vertexmask = bits(i for i in range(len(V)) if 1<<i in faces)
    R = np.max(abs(V),axis=0)
    def grid(m):
        X = np.array(list(product(*(range(-m*a,m*a+1) for a in R))),dtype=np.int64)
        glue = np.all((X[:,:r]-X[:,2:2+r])%2==0,axis=1)
        glue &= np.all(X[:,r:2]%2==0,axis=1) & np.all(X[:,2+r:]%2==0,axis=1)
        X = X[glue]
        gap = m*H[:,d]-X@H[:,:d].T
        keep = (gap>=0).all(axis=1)
        return X[keep],gap[keep]
    X,gap = grid(1)
    def split(v):
        return tuple(v[:2]),tuple(v[2:])
    def orb(v):
        a,b = split(v)
        return {tuple(s*x for x in a)+tuple(t*y for y in b)
                for s,t in product((1,-1),repeat=2)}
    vmap = {tuple(v):i for i,v in enumerate(V)}
    summary = Counter()
    tetra = None
    for f in sorted(faces-{0},key=int.bit_count):
        dim[f] = 1+max(dim[g] for g in dim if (f&g)==g)
        I = [i for i in range(len(V)) if f & vertexmask & (1<<i)]
        F = {tuple(V[i]) for i in I}
        active = [j for j,mask in enumerate(masks) if f&mask==f]
        pts = {tuple(v) for v in X[(gap[:,active]==0).all(axis=1)]}
        def transform(v,s,t):
            a,b = split(v)
            return tuple(s*x for x in a)+tuple(t*y for y in b)
        stabilizer = [(s,t) for s,t in product((1,-1),repeat=2)
                      if all(transform(v,s,t) in F for v in F)]
        if dim[f]>1:
            assert any(all(transform(v,s,t)==v for s,t in stabilizer) for v in pts)
        if f==top:
            continue
        pure = any(not any(v[:2]) or not any(v[2:]) for v in pts)
        singleton = any(len(orb(v)&pts)==1 for v in pts)
        pairs = tuple(sum(transform(v,s,t) in F and transform(v,s,t)!=v for v in F)//2
                      for s,t in ((1,-1),(-1,1)))
        if not pure:
            assert max(pairs)<=1, (K,F,pairs)
        if not singleton:
            assert len(F)==dim[f]+1 and dim[f] in (1,3), (K,F,pairs)
            summary["no singleton: dimension "+str(dim[f])] += 1
            if dim[f]==3 and tetra is None:
                tetra = (sorted(tuple(map(int,v)) for v in F),len(pts),stabilizer,pairs)
        else:
            summary["singleton orbit on face"] += 1
    assert dim[top]==d
    if detail:
        def fixed(Y):
            return (len(Y),int((Y[:,2:]==0).all(axis=1).sum()),
                    int((Y[:,:2]==0).all(axis=1).sum()),1)
        C,E = [],[]
        for m in (1,2):
            Y,D = grid(m)
            C.append(fixed(Y))
            E.append(fixed(Y[(D>0).all(axis=1)]))
        print("explicit case",K,"rank",r,"nonempty face counts",sorted(Counter(
              i for i in dim.values() if i>=0).items()),"global orbit audit",dict(summary),
              "exceptional tetrahedron (vertices, #lattice pts, stabilizer, pair counts)",tetra,
              "closed/interior at 1,2",C,E,flush=True)
    return summary

# Test the possible obstruction to the minimal-hull search: on a proper
# face, either an orbit restricts to a monomial or the face is a simplex.
for q in (2,3):
    total = Counter()
    n = 0
    for u,v,ka,kb in product((1,3),(1,3),(1,2),(1,2)):
        for w,z in product(range(1,2*kb,2),range(1,2*ka,2)):
            tail = (0,)*(q-2)
            K = [((u,0),(w,0)+tail),((0,z),(0,v)+tail),
                 ((0,2*ka),(0,0)+tail),((0,0),(2*kb,0)+tail)]
            if q==3:
                K.append(((0,0),(0,0,2)))
            total.update(audit(K,2,detail=(u,v,ka,kb,w,z)==(1,1,1,1,1,1)))
            n += 1
    print("rank 2, split 2+",q,"hulls",n,"proper-face totals",dict(total),flush=True)

for K in [
    [((0,0),(2,-2)),((1,0),(3,-2)),((2,-2),(0,0)),((2,2),(0,0))],
    [((0,0),(0,2,0)),((0,0),(0,2,4)),((0,2),(0,0,0)),((1,0),(1,0,0))]
]:
    audit(K,1,detail=True)
```
