```python
import itertools as it
import numpy as np

# Three Z/6 layers. Both directions on pair {1,2} are unions of
# cosets of <2>. The other four cross masks and all diagonal masks
# are unrestricted, so seeds need not be specified in advance.
N = 6
masks = range(64)
def rot(a, k):
    return ((a << k) | (a >> (6-k))) & 63
def neg(a):
    return sum(1 << ((-i) % 6) for i in range(6) if a >> i & 1)
def add(a, b):
    s = 0
    for i in range(6):
        if b >> i & 1:
            s |= rot(a, i)
    return s

pc = np.array([a.bit_count() for a in masks], dtype=np.int16)
plus = np.array([[add(a,b) for b in masks] for a in masks], dtype=np.uint8)
ds = np.array([a for a in masks if not a & neg(a)], dtype=np.uint8)
ds3 = np.array(list(it.product(ds, repeat=3)), dtype=np.uint8)
edges = [(a,b) for a in masks for b in masks if not a & neg(b)]
# Translating layer 1 and layer 2 independently puts pairs 01 and
# 02 in these normal forms. The remaining pair stays coset-invariant.
reps = [(a,b) for a,b in edges if (a,b) == min(
    (rot(a,k),rot(b,(-k)%6)) for k in range(6))]
stable = [(a,b) for a,b in edges if rot(a,2)==a and rot(b,2)==b]
assert (len(ds),len(edges),len(reps),len(stable)) == (9,729,130,9)

def witnesses(q):
    """Integer x>0, Qx>0 for each feasible 3x3 input; zero otherwise."""
    out = np.zeros((len(q),3), dtype=np.int32)
    # A nonpositive row or nonpositive sum of rows is a left certificate.
    ix = np.flatnonzero((q.max(axis=2)>0).all(axis=1) &
                        (q.sum(axis=1)>0).any(axis=1))
    if not len(ix):
        return out
    a = q[ix].astype(np.int32)
    units = (a.sum(axis=2)>0).all(axis=1)
    out[ix[units]] = 1
    ix, a = ix[~units], a[~units]
    if not len(ix):
        return out
    for i,j in [(0,1),(1,2),(2,0)]:
        keep = (a[:,i]+a[:,j]>0).any(axis=1)
        ix,a = ix[keep],a[keep]
    if not len(ix):
        return out

    # C = [I;Q]. Intersect Cx >= 0 with sum(x)=1. Every vertex
    # of this bounded polygon lies on two independent homogeneous
    # constraint planes; their cross product is its ray direction.
    # A strict point exists iff the sum of all feasible rays is strict.
    c = np.concatenate((np.broadcast_to(np.eye(3,dtype=np.int32),
                         (len(ix),3,3)),a),axis=1)
    s = np.zeros_like(out[ix])
    for i,j in it.combinations(range(6),2):
        v = np.cross(c[:,i],c[:,j])
        v *= np.sign(v.sum(axis=1)).astype(np.int32)[:,None]
        ok = (v>=0).all(axis=1) & (np.einsum('bij,bj->bi',a,v)>=0).all(axis=1)
        s[ok] += v[ok]
    ok = (s>0).all(axis=1) & (np.einsum('bij,bj->bi',a,s)>0).all(axis=1)
    out[ix[ok]] = s[ok]
    return out

def verify_hit(A,x):
    F = [set() for _ in range(18)]
    for i,g,j,h in it.product(range(3),range(6),range(3),range(6)):
        if int(A[i,j]) >> ((h-g)%6) & 1:
            F[6*i+g].add(6*j+h)
    gaps = []
    for v in range(18):
        assert v not in F[v] and all(v not in F[u] for u in F[v])
        S = set().union(*(F[u] for u in F[v])) - F[v] - {v}
        gaps.append(sum(int(x[u//6]) for u in F[v])-
                    sum(int(x[u//6]) for u in S))
    assert min(gaps)>0
    print("HIT masks, weights, explicit gaps:",A.tolist(),x.tolist(),gaps)

# LUT indexed by forced cross returns and actual internal mask.
diag = np.array([[2*int(pc[d])-int(pc[t|d|int(plus[d,d])])
                  for d in masks] for t in masks],dtype=np.int16)
diagupper = diag[:,ds].max(axis=1)
def search():
    bc = list(it.product(reps,stable))
    A = np.zeros((len(bc),3,3),dtype=np.uint8)
    A[:,0,2],A[:,2,0] = np.array([b for b,c in bc]).T
    A[:,1,2],A[:,2,1] = np.array([c for b,c in bc]).T
    nroot = nsurvive = nleaf = 0
    for a0,a1 in reps:
        A[:,0,1],A[:,1,0] = a0,a1
        T = np.zeros_like(A)
        for k in range(3):
            T |= plus[A[:,:,k,None],A[:,None,k,:]]
        T |= A
        # Initially no internal arc is forced. Off diagonal, adding
        # internal arcs can only enlarge T. On the diagonal maximize
        # the exact entry over all nine internal masks independently.
        upper = 2*pc[A]-pc[T]
        for i in range(3):
            upper[:,i,i] = diagupper[T[:,i,i]]
        live = np.flatnonzero(witnesses(upper)[:,0])
        nroot += len(A)
        nsurvive += len(live)
        for start in range(0,len(live),48):
            bix = live[start:start+48]
            p,t = A[bix],T[bix]
            q = np.empty((len(bix),len(ds3),3,3),dtype=np.int16)
            for i,j in it.product(range(3),repeat=2):
                if i==j:
                    q[:,:,i,i] = diag[t[:,i,i,None],ds3[:,i]]
                else:
                    # All paths through layer i or j use exactly one
                    # internal arc; intermediate third layer is in t.
                    new = plus[p[:,i,j,None],ds3[:,i]|ds3[:,j]]
                    q[:,:,i,j] = 2*pc[p[:,i,j,None]]-pc[t[:,i,j,None]|new]
            w = witnesses(q.reshape(-1,3,3))
            hit = np.flatnonzero(w[:,0])
            if len(hit):
                h = int(hit[0])
                u,d = divmod(h,len(ds3))
                actual = p[u].copy()
                np.fill_diagonal(actual,ds3[d])
                verify_hit(actual,w[h])
                return
            nleaf += len(bix)*len(ds3)
    print("MISS; canonical cross tuples:",nroot,
          "surviving upper bound:",nsurvive,"exact leaf matrices tested:",nleaf)
    print("represented named assignments (fixed coset-stable pair):",
          len(edges)**2*len(stable)*len(ds3))
search()
```
