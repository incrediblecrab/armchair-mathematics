```python
import itertools as it
import math
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import numpy as np
from scipy.spatial import ConvexHull

masks = [1,128,129,143,159,175,215,235,241,245,249,255]
large = masks[3:]
partners = {
    1:large, 128:large, 129:large, 143:[241,245,249,255],
    159:[235,241,245,249,255], 175:[215,241,245,249,255],
    215:[235,249,255], 235:[245,255], 241:[255], 245:[255],
    249:[255], 255:[255]}
valid = {(a,b) for a,bs in partners.items() for b in bs}
assert len(valid) == 50

V = ((np.arange(32)[:,None] >> np.arange(5)) & 1).astype(np.int32)
perms = [[(a*i+b)%5 for i in range(5)] for a in (1,-1) for b in range(5)]
G = [(V[:,p] @ (1 << np.arange(5))).tolist() for p in perms]
orb = sorted({tuple(sorted({g[v] for g in G})) for v in range(32)})
layers = {m:V[[v for j,o in enumerate(orb) if m>>j & 1 for v in o]] for m in masks}

def exact_normals(A,B):
    P = np.unique((A[:,None,:]+B[None,:,:]).reshape(-1,5),axis=0)
    # Qhull only proposes directions. Certify the facets independently below.
    H = ConvexHull(P).equations[:,:5]
    H = np.unique(np.round(H/np.abs(H).max(axis=1)[:,None],9),axis=0)
    normals = set()
    for row in H:
        r = [Fraction(float(x)).limit_denominator(64) for x in row]
        l = math.lcm(*(x.denominator for x in r))
        normals.add(tuple(int(l*x) for x in r))
    H = np.array(sorted(normals), dtype=np.int32)
    scores = P @ H.T
    tight = scores == scores.max(axis=0)
    facets = tuple(int.from_bytes(row.tobytes(),"little")
                   for row in np.packbits(tight.T,axis=1,bitorder="little"))
    assert len(set(facets)) == len(facets)

    # Every candidate is supporting by construction. Certify completeness
    # recursively: a nonempty collection of actual facets closed under
    # crossing every ridge is complete, by connectivity of the facet graph.
    # A proper inclusion chain of length k in a face of dimension <= k
    # certifies dimension k. The recursion verifies these chains as well.
    @lru_cache(None)
    def certify(face,k):
        if not k:
            assert face.bit_count() == 1
            return ()
        cuts = sorted({face & f for f in facets}-{0,face},
                      key=int.bit_count,reverse=True)
        children = []
        for s in cuts:
            if s.bit_count() < k:
                break
            if all((s & t) != s for t in children):
                children.append(s)
        assert len(children) >= k+1
        ridges = Counter(q for s in children for q in certify(s,k-1))
        if k == 1:
            assert len(children) == 2
        else:
            assert ridges and set(ridges.values()) == {2}
        return tuple(children)

    assert set(certify((1<<len(P))-1,5)) == set(facets)
    certify.cache_clear()
    return H, (A @ H.T).max(0), (B @ H.T).max(0)

@lru_cache(None)
def grid(m):
    X = np.array(list(it.product(range(m+1),repeat=5)),dtype=np.int32)
    powers = (m+1)**np.arange(5,dtype=np.int64)
    codes = np.column_stack([X[:,p] @ powers for p in perms])
    keep = codes[:,0] == codes.min(1)
    sizes = 1+np.count_nonzero(np.diff(np.sort(codes[keep],axis=1),axis=1),axis=1)
    assert set(sizes) <= {1,5,10} and int(sizes.sum()) == len(X)
    # Each size-five orbit has exactly one fixed point for a given reflection.
    weights = np.column_stack((sizes,sizes==1,sizes<10,sizes==10)).astype(np.int64)
    return X[keep],weights

@lru_cache(None)
def refl_grid(m):
    x = np.array(list(it.product(range(m+1),repeat=3)),dtype=np.int32)
    return x[:,[0,1,2,2,1]]

def slices(m,H,hA,hB,reflection_only=False):
    if reflection_only:
        X = refl_grid(m)
    else:
        X,weights = grid(m)
    dot = X @ H.T
    out = []
    for z in range(m+1):
        # The normal fan of A+B refines both summand fans. Its rays suffice
        # even at z=0,m, including when a summand has lower dimension.
        inside = np.all(dot <= (m-z)*hA+z*hB,axis=1)
        out.append(np.count_nonzero(inside) if reflection_only
                   else weights[inside].sum(axis=0))
    return np.array(out)

def denominator(cycles):
    p = [1]
    for k in cycles:
        p = np.convolve(p,[1]+[0]*(k-1)+[-1])
    return p

den = [denominator(c) for c in ([1]*7,[1,1,5],[1,1,1,2,2])]
def decompose(T):
    D,R,F = T.T
    v = np.column_stack((D+4*R+5*F,D+4*R-5*F,2*(D-R),2*(D-R)))
    assert np.all(v%10 == 0)
    return v//10

hist = {True:Counter(),False:Counter()}
records = {}
for a,b in it.combinations_with_replacement(masks,2):
    if b not in large:
        continue
    ok = (a,b) in valid
    H,hA,hB = exact_normals(layers[a],layers[b])
    ss = [slices(m,H,hA,hB) for m in range(7 if ok else 3)]
    N = np.array([s.sum(axis=0)[:3] for s in ss])
    T = np.column_stack([np.convolve(N[:,j],den[j])[:len(N)] for j in range(3)])
    mult = decompose(T)
    n = (a&126).bit_count()+(b&126).bit_count()
    free = tuple(map(int,ss[2][:,3]))
    sign = int(mult[2,1])
    assert sign == sum(free)-2*n+2
    hist[ok][sign] += 1
    if ok:
        # Fixed reflection dimension 4 and denominator dividing 2 imply
        # (1-t^2)^5 L(t) has degree <=9. Thus (1+t)^3 phi(t) has degree
        # <=9; checking degrees 7..9 of phi certifies its entire tail.
        NF = list(N[:,2])+[int(slices(m,H,hA,hB,True).sum()) for m in (7,8,9)]
        tail = np.convolve(NF,den[2])[7:10]
        if np.any(tail):
            print("NONPOLYNOMIAL OR NONZERO TAIL",a,b,NF,tail.tolist())
        # For rotations the fixed polygon has integral vertices: each
        # layer's fixed slice is a constant endpoint or the diagonal segment.
        # The identity numerator also has degree <=6 by ordinary Ehrhart.
    records[a,b] = (n,free,N,T,mult)

print("Degree-two sign histograms (multiplicity: number of unordered pairs)")
for ok in (False,True):
    print("face-valid",ok, sorted(hist[ok].items()))
survivors = np.stack([records[p][4] for p in sorted(valid)])
print("Per degree: minima, maxima, zero counts, totals; columns 1,sign,V1,V2")
for i in range(7):
    X = survivors[:,i,:]
    print(i,X.min(0).tolist(),X.max(0).tolist(),(X==0).sum(0).tolist(),X.sum(0).tolist())
print("Valid pairs missing sign in every degree:",np.sum(np.all(survivors[:,:,1]==0,axis=1)))
print("All failures among valid pairs:")
for p in sorted(valid):
    if np.any(records[p][4]<0):
        print(p, records[p][2].tolist(), records[p][3].tolist(), records[p][4].tolist())
print("Degree-two deficits among rejected pairs:",
      [(p,records[p][0],records[p][1]) for p in records if p not in valid and records[p][4][2,1]<0])
genuine = sorted((p for p in valid if p[0] in large),
                 key=lambda p:(records[p][4][2,1],records[p][0],p))
for p in genuine[:3]:
    n,free,N,T,mult = records[p]
    print("Two nonconstant layers:",p,"n",n,"free slices",free,"N",N.tolist(),
          "phi traces",T.tolist(),"multiplicities",mult.tolist())
```
