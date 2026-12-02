```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb
import networkx as nx

# Catalogue-independent exclusion test for the negative hulls with n=2d+1
# or 2d+2 rays: enumerate necessary face enumerators of NONCENTRAL flag
# triangulations. Smooth Fano gives exactly one non-ray lattice point, 0.
# Write S=link(0). Flagness makes S induced on the neighbors of 0.
# If there are r nonneighbors, 1 <= r <= n-2d since a flag (d-1)-sphere
# needs at least 2d vertices (a facet and its distinct opposite vertices).
# Consequently S has either 2d or 2d+1 vertices in this test.

@lru_cache(None)
def component_ok(kind, n):
    # For |S|=2d+b each complement degree is in [1,b+1]:
    # link(v) needs >=2(d-1) vertices, and v cannot be a cone point.
    # For b<=1 each complement component is a path or a cycle. The
    # independence complex of each component must itself be a sphere:
    # take the link of a facet of the join of all the other components.
    C = nx.path_graph(n) if kind == "path" else nx.cycle_graph(n)
    facets = [tuple(sorted(f)) for f in nx.find_cliques(nx.complement(C))]
    ranks = {len(f) for f in facets}
    if len(ranks) != 1:
        return False
    ridges = Counter(f[:i]+f[i+1:] for f in facets for i in range(len(f)))
    return set(ridges.values()) == {2}

allowed = [(kind,n) for kind in ("path","cycle")
           for n in range(2 if kind=="path" else 3,16)
           if component_ok(kind,n)]
print("complement components passing purity and two-facets-per-ridge:", allowed)
assert allowed == [("path",2),("cycle",5)]
# Thus S is a join of d copies of S^0, or of C5 and d-2 copies of S^0.

def convolution(a,b):
    ans = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            ans[i+j] += x*y
    return tuple(ans)

def add_faces(out, f, shift):
    for i,x in enumerate(f):
        out[i+shift] += x

def numerator(d,faces):
    # faces is the flag d-ball's face enumerator by cardinality.
    h = tuple(sum((-1)**(j-i)*comb(d+1-i,j-i)*faces[i]
                  for i in range(j+1)) for j in range(d+2))
    if h[-1]!=0 or h[-2]!=1 or h[:-1]!=h[-2::-1]:
        return
    g = []
    for j in range(d//2+1):
        g.append(h[j]-sum(comb(d-2*i,j-i)*u for i,u in enumerate(g)))
    return tuple(g)

@lru_cache(None)
def pair_faces(sizes):
    f = (1,)
    for m in sizes:
        if m:
            f = convolution(f,(1,m))
    return f

def link_base(d,b):
    f = pair_faces((2,)*(d-2*b))
    return convolution(f,(1,5,5)) if b else f

def initial(d,b):
    f = [0]*(d+2)
    s = link_base(d,b)
    add_faces(f,s,0)
    add_faces(f,s,1)  # all faces of the closed star of 0
    return f

def one_outside(d,b):
    # b=0 or 1. Its neighbors in each S^0 are classified by cardinality;
    # if present, the C5 neighbors are enumerated as a labeled subset.
    k = d-2*b
    for sizes in combinations_with_replacement(range(3),k):
        if 0 in sizes: continue  # purity of the outside vertex link
        for mask in range(32 if b else 1):
            factors = pair_faces(sizes)
            if b:
                V = {i for i in range(5) if mask>>i & 1}
                E = [(i,(i+1)%5) for i in V if (i+1)%5 in V]
                if not E or {i for e in E for i in e} != V: continue
                factors = convolution(factors,(1,len(V),len(E)))
            f = initial(d,b)
            add_faces(f,factors,1)
            yield f

def two_outside(d):
    # For each of the d opposite pairs, each endpoint has one of four
    # adjacency masks to the two labeled outside vertices. Pair swaps and
    # permutations of pairs lose no possibilities.
    types = list(combinations_with_replacement(range(4),2))
    for pairs in combinations_with_replacement(types,d):
        p = tuple(sum(bool(m&1) for m in P) for P in pairs)
        q = tuple(sum(bool(m&2) for m in P) for P in pairs)
        both = tuple(sum(m==3 for m in P) for P in pairs)
        kp,kq,kb = (sum(x!=0 for x in z) for z in (p,q,both))
        for edge in (False,True):
            if not edge and min(kp,kq)!=d: continue
            if edge:
                if kb!=d-1: continue  # link of this edge is pure, dimension d-2
                # A nonextendible maximal clique through just p or just q
                # must have size d+1. A deficient link must extend across pq.
                if (kp<d and p!=both) or (kq<d and q!=both): continue
            f = initial(d,0)
            add_faces(f,pair_faces(p),1)
            add_faces(f,pair_faces(q),1)
            if edge: add_faces(f,pair_faces(both),2)
            yield f

for d,a in product((6,7),(1,2)):
    union = set()
    for r in range(1,a+1):
        cases = one_outside(d,a-r) if r==1 else two_outside(d)
        before = 0
        freq = Counter()
        for f in cases:
            before += 1
            g = numerator(d,f)
            if g is not None:
                assert g[:2]==(1,a)
                freq[g] += 1
        union.update(freq)
        print("d,n,r =",d,2*d+a,r,"pure profiles tested =",before,
              "palindromic gamma profiles with multiplicity =",dict(sorted(freq.items())))
    print("possible negative gamma vectors for a noncentral quadratic triangulation:",
          d,2*d+a,sorted(g for g in union if min(g)<0))
```
