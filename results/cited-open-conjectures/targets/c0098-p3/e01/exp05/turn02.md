```python
from itertools import combinations
from sympy import primerange, primitive_root

# If a base point lies on no base trisecant, its k-1 chords already
# give k+(k-1)h directions. A chord between two other bases adds
# at least h-(k-3): the two endpoint star lines cannot duplicate any
# of its h interior directions, and each other star line can duplicate
# at most one. Thus every such base, including every conic, gives >=p+2.
# Search the complementary incidence types exhaustively for k=5 and 6.

def canon(w, p):
    w = tuple(x % p for x in w)
    u = pow(next(x for x in w if x), -1, p)
    return tuple(x*u % p for x in w)

def diff(u, v, t):
    return tuple(x-t*y for x,y in zip(u,v))

def det(u,v,w,p):
    a,b,c = u
    x,y,z = v
    i,j,k = w
    return (a*(y*k-z*j)+b*(z*i-x*k)+c*(x*j-y*i)) % p

def affine_triples(p):
    # Three finite points on a projective line with the node at infinity,
    # modulo affine transformations and permutation.
    remaining = set(range(2,p))
    while remaining:
        t = min(remaining)
        yield t
        a = pow(t,-1,p)
        b = pow(1-t,-1,p)
        remaining.difference_update(x % p for x in (t,1-t,a,1-a,b,1-b))

def bases(p,k):
    x,y,z = (1,0,0),(0,1,0),(0,0,1)
    if k == 5:
        # Two trisecants sharing one base.
        yield ("bowtie",), [x,y,z,(1,1,0),(1,0,1)]
        return
    # If two triples of bases are disjoint, normalize their line
    # intersection to x. It can belong to at most one selected triple.
    types = list(affine_triples(p)) + [None]
    for i,t in enumerate(types):
        for u in types[i:]:
            if t is None and u is None:
                continue
            P = [y,(1,1,0), x if t is None else (t,1,0)]
            Q = [z,(1,0,1), x if u is None else (u,0,1)]
            yield ("two triples",t,u), P+Q
    # Otherwise three covering trisecants form a triangle: its three
    # vertices and one additional base on each side. Diagonal scalings
    # normalize two of those additional bases.
    for t in range(1,p):
        yield ("triangle",t), [x,y,z,(1,1,0),(1,0,1),(0,1,t)]

def search(p,k):
    g = int(primitive_root(p))
    h = (p-1)//k
    powers = [pow(g,i,p) for i in range(p-1)]
    H = powers[::k]
    best = p*p+p+2
    witness = None
    geometries = 0
    for name,V in bases(p,k):
        geometries += 1
        assert len({canon(v,p) for v in V}) == k
        assert any(det(*tri,p) for tri in combinations(V,3))
        covered = set()
        for tri in combinations(range(k),3):
            if not det(*(V[i] for i in tri),p):
                covered.update(tri)
        assert len(covered) == k
        ids = {}
        def bit(w):
            q = canon(w,p)
            return 1 << ids.setdefault(q,len(ids))
        start = sum(bit(v) for v in V)
        # Each bit represents one monic linear LCM factor, indexed by
        # normalized F_p coordinates rather than by a cubic-field log.
        masks = {}
        for j in range(1,k):
            for i in range(j):
                shifts = []
                for d in range(k):
                    m = 0
                    for t in powers[d::k]:
                        m |= bit(diff(V[i],V[j],t))
                    assert m.bit_count() == h
                    shifts.append(m)
                masks[i,j] = shifts
        exps = [0]*k
        def visit(j,m):
            nonlocal best,witness
            for b in range(k):
                exps[j] = b
                n = m
                for i in range(j):
                    n |= masks[i,j][(b-exps[i]) % k]
                count = n.bit_count()
                if count >= best:
                    continue
                if j+1 < k:
                    visit(j+1,n)
                else:
                    best = count
                    witness = (name,V[:],tuple(exps))
        visit(1,start)
    name,V,E = witness
    W = [tuple(x*powers[e] % p for x in v) for v,e in zip(V,E)]
    A = [(0,0,0)]+[tuple(x*t % p for x in w) for w in W for t in H]
    assert len(set(A)) == p
    determinant = next(n for tri in combinations(W,3) if (n:=det(*tri,p)))
    D = {canon(diff(v,w,1),p) for v,w in combinations(A,2)}
    assert len(D) == best
    print("p,k,h", (p,k,h), "geometries",geometries, "nonpivot minimum",best,
          "gap over p",best-p,"winner",(name,E),"det",determinant,flush=True)
    if best <= p:
        print("COUNTEREXAMPLE points",sorted(A),"directions",sorted(D),flush=True)
        raise SystemExit

for k,limit in [(5,251),(6,79)]:
    for p in map(int,primerange(5,limit+1)):
        if (p-1) % k == 0:
            search(p,k)
```
