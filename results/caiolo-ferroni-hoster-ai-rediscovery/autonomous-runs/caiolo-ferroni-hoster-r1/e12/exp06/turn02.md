```python
from fractions import Fraction
from math import comb
import numpy as np
import sympy as sp

C = [
    (128, 29894, 480087, 1079249, 200507),
    (3110, 598571, 8440942, 17104911, 2908138),
    (8364, 1687988, 24169672, 49368936, 8436576),
    (5472, 1150080, 16705008, 34399392, 5910720),
]
B = (1, 850, 22214, 66554, 15178)

def scaled(g, z):
    p, q = z.numerator, z.denominator
    return sum(c * (-p)**i * q**(4-i) for i, c in enumerate(g))

points = list(map(Fraction, (0, "1/32", "1/4", 1, 6)))
for name, g in zip(("C0", "C1", "C2", "C3", "B"), C + [B]):
    vals = [scaled(g, z) for z in points]
    print("all-k separators", name, vals, flush=True)
    assert all((-1)**i * v > 0 for i, v in enumerate(vals))

# Independently construct each labelled flat from the ranks of ALL subsets.
# An arc (u,v,a) denotes the column e_u - 2**a e_v.
def direct(arcs, marks):
    m, n = len(marks), len(arcs) + len(marks)
    marked = np.array([sum(1 << v for j,v in enumerate(marks) if s >> j & 1)
                       for s in range(1 << m)], dtype=np.int32)
    misses = [(marked & W) == 0 for W in range(512)]
    rank = np.empty((1 << len(arcs), 1 << m), dtype=np.uint8)
    for S, row in enumerate(rank):
        adj = [[] for _ in range(9)]
        for i,(u,v,a) in enumerate(arcs):
            if S >> i & 1:
                adj[u].append((v,-a))
                adj[v].append((u,a))
        pot = [None] * 9
        row.fill(9)
        for v in range(9):
            if pot[v] is not None:
                continue
            pot[v], W, balanced, stack = 0, 0, True, [v]
            while stack:
                u = stack.pop()
                W |= 1 << u
                for w, delta in adj[u]:
                    want = pot[u] + delta
                    if pot[w] is None:
                        pot[w] = want
                        stack.append(w)
                    elif pot[w] != want:
                        balanced = False
            if balanced:
                row -= misses[W]
    rank = rank.ravel()
    assert rank[-1] == 9
    masks = np.arange(1 << n, dtype=np.int32)
    closure = masks.copy()
    for j in range(n):
        R = rank.reshape(-1, 2, 1 << j)
        D = closure.reshape(R.shape)
        D[:,0,:] |= (R[:,0,:] == R[:,1,:]).astype(np.int32) << j
    F = masks[closure == masks]
    level = rank[F].astype(int)
    del masks
    labels = []
    for j in range(n):
        bit = 1 << j
        above = closure[F | bit]
        src = np.flatnonzero(((above ^ F) & (2*bit-1)) == bit)
        dst = np.searchsorted(F, above[src])
        assert np.all(F[dst] == above[src]) and np.all(level[dst] == level[src]+1)
        labels.append((src,dst))
    del rank, closure

    # A P = Z(-x)[:,top], A_FG=(-1)^d(1+x+...+x^d) on F<=G.
    # Reverse label order sums down each interval exactly once, along its
    # unique increasing saturated chain. Object arrays use Python integers.
    P = np.zeros((len(F),10), dtype=object)
    P[np.arange(len(F)),9-level] = [(-1)**int(9-i) for i in level]
    layers = [np.flatnonzero(level == r) for r in range(10)]
    for r in range(9,0,-1):
        w = 10-r
        Z = np.zeros((len(F),w), dtype=object)
        Z[layers[r]] = P[layers[r],:w]
        for src,dst in reversed(labels):
            Z[src] += Z[dst]
        for q in range(r):
            ids, d = layers[q], r-q
            V = (-1)**(d+1) * Z[ids]
            for j in range(d+1):
                P[ids,j:j+w] += V
    H = tuple(map(int,P[0,:9]))
    assert P[0,9] == 0 and H == H[::-1]
    return [len(a) for a in layers], H

def sturm(H):
    x = sp.Symbol("x")
    seq = sp.Poly.from_list(H[::-1],x,domain=sp.QQ).sturm()
    def variations(xs):
        ss = [sp.sign(v) for v in xs if v]
        return sum(a != b for a,b in zip(ss,ss[1:]))
    return (variations([p.LC()*(-1)**p.degree() for p in seq]),
            variations([p.eval(0) for p in seq]))

def expand(g):
    return tuple(sum(c * comb(8-2*i,j-i) for i,c in enumerate(g)
                     if i <= j <= 8-i) for j in range(9))

paths = [(0,2,3,1), (0,4,5,1), (0,6,7,8,1)]
for h, exps in enumerate([((1,2),(1,3),(2,3)), ((1,2),(1,3),(1,4))]):
    arcs = [(u,v,0) for path in paths for u,v in zip(path[:-2],path[1:-1])]
    arcs += [(path[-2],1,a) for path,aa in zip(paths,exps) for a in aa]
    counts,H = direct(arcs,range(9))
    G = tuple(u+v+h*b for u,v,b in zip(C[0],C[1],B))
    assert H == expand(G)
    print("direct theta k=1 h=",h,"rank sizes",counts,"H",H,"V",sturm(H),flush=True)

for a, center, ref in [(0,False,(2144,377122,5113321,10125382,1696024)),
                       (-1,True,(2742,512978,7171729,14486398,2461370))]:
    arcs = [(3*r+c,3*r+c+1,0) for r in range(3) for c in range(2)]
    arcs += [(3*r+c,3*r+c+3,a if c else 0) for r in range(2) for c in range(3)]
    counts,H = direct(arcs,[v for v in range(9) if center or v != 4])
    assert H == expand(ref)
    print("direct grid a=",a,"center",center,"rank sizes",counts,"H",H,"V",sturm(H),flush=True)

# Optional stronger diagnostic: exact signs at the four Boolean gamma roots.
A = [1]
for n in range(2,10):
    A = [(j+1)*(A[j] if j<len(A) else 0)+(n-j)*(A[j-1] if j else 0)
         for j in range(n)]
boolean = []
for j in range(5):
    boolean.append(A[j]-sum(c*comb(8-2*i,j-i) for i,c in enumerate(boolean)))
assert expand(boolean) == tuple(A)
Q = 65536
L = (139,3094,20749,259300)
basis = [C[0],C[1],tuple(v+b for v,b in zip(C[1],B)),C[2],C[3]]
for j,l in enumerate(L):
    assert scaled(boolean,Fraction(l,Q))*scaled(boolean,Fraction(l+1,Q)) < 0
    bounds = [sum(min((-1)**j*c*(-l)**i,(-1)**j*c*(-l-1)**i)*Q**(4-i)
                  for i,c in enumerate(g)) for g in basis]
    assert min(bounds)>0
    print("Boolean root",j+1,"minimum signed lower bound times 65536^4",min(bounds))
```
