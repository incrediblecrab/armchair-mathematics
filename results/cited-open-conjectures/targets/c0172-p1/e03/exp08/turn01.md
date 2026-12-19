```python
from itertools import product, permutations, combinations
from collections import Counter, defaultdict

C = range(4)
rim = (0, 2, 8, 3)
holes = ((0, 1, 7, 3), (1, 4, 8, 7))
frame = [tuple(map(int, s)) for s in "016 024 046 146 248 357 358 578".split()]
Q = [(0, 2*j+1, 2*j+2, 2*j+3) for j in range(5)]

def neighbors(faces):
    N = defaultdict(set)
    for f in faces:
        assert len(set(f)) == 3
        for a,b in combinations(f, 2):
            N[a].add(b)
            N[b].add(a)
    return N

def spectrum(N, c):
    return {u: len({c[v] for v in ns}) for u,ns in N.items()}

def guard(faces, c, face):
    x = len(c)
    a,b,d = face
    assert len({c[a], c[b], c[d]}) == 3
    c.append(6 - c[a] - c[b] - c[d])
    faces.extend(((x,a,b), (x,b,d), (x,d,a)))

# Compute the cap-table slice with rainbow outer rim 0283 = 0123.
# Every guard is assigned its missing color. No other edge-properness is imposed.
opts = tuple(product(range(2), (1,2,3)))  # pole orientation, path length
paths = {}
for r in product(C, repeat=4):
    a,x,b,y = r
    for m in (1,2,3):
        for mid in product(C, repeat=m-1):
            seq = (x,) + mid + (y,)
            if all(len({p,s,t}) == 3 for p in (a,b) for s,t in zip(seq,seq[1:])):
                paths[r,m] = mid
                break

witness = {}
nframe = Counter()
for inner in product(C, repeat=5):
    base = [None]*9
    for u,k in zip(rim, C):
        base[u] = k
    for u,k in zip((1,4,5,6,7), inner):
        base[u] = k
    if any(len({base[u] for u in ns}) < 3 for ns in ((0,4,8),(3,7,8),(0,1,4))):
        continue
    fills = []
    for h in holes:
        good = {}
        for o,m in opts:
            f = h[o:] + h[:o]
            k = (tuple(base[u] for u in f), m)
            if k in paths:
                good[o,m] = (f, paths[k])
        fills.append(good)
    for s,t in product(*fills):
        nframe[s,t] += 1
        if (s,t) in witness:
            continue
        faces, c = frame.copy(), base.copy()
        for (a,x,b,y), mid in (fills[0][s], fills[1][t]):
            seq = [x] + list(range(len(c),len(c)+len(mid))) + [y]
            c.extend(mid)
            for i,j in zip(seq,seq[1:]):
                for p in (a,b):
                    guard(faces, c, (p,i,j))
        N = neighbors(faces)
        assert set(N) == set(range(len(c)))
        assert min(spectrum(N,c).values()) >= 3
        witness[s,t] = (faces,c)

print("cap options:", opts)
print("locally satisfying base-frame counts, rows/columns in option order:")
for s in opts:
    print([nframe[s,t] for t in opts])
print("cap option pairs with a checked fully satisfied rainbow rim:", len(witness), "/ 36")

# Generate the annulus by its triangles. The wrap gap is 9,10,11,0.
V = tuple(range(12,17))
T = tuple(range(17,22))
ring = []
W = []
for i in range(5):
    k = (i+1)%5
    p,q,r = 2*i,2*i+1,2*k
    arc = [q]
    while arc[-1] != r:
        arc.append((arc[-1]+1)%12)
    w,fan = (q,V[k]) if i%2 == 0 else (r,V[i])
    W.append(w)
    ring.extend(((V[i],p,q), (V[i],T[i],w), (V[k],T[i],w)))
    ring.extend((fan,a,b) for a,b in zip(arc,arc[1:]))
N = neighbors(ring)
assert all(N[T[i]] == {V[i],V[(i+1)%5],W[i]} for i in range(5))
iv = [sorted(N[v] & set(range(12))) for v in V]

def ring_join(z):
    nv = nt = 0
    first = None
    for v in product(C, repeat=5):
        if len({v[0],z[0],z[1]}) != 3:
            continue
        if any(len({v[i],v[(i+1)%5],z[W[i]]}) != 3 for i in range(5)):
            continue
        nv += 1
        # The ring guard satisfies v0. The remaining v's see two t's
        # plus precisely the inner vertices in iv[i].
        ok = [None] + [{(a,b) for a in C for b in C
                        if len({a,b} | {z[j] for j in iv[i]}) >= 3}
                       for i in range(1,5)]
        for t in product(C, repeat=5):
            if all((t[i-1],t[i]) in ok[i] for i in range(1,5)):
                nt += 1
                if first is None:
                    first = (v,t)
    return nv,nt,first

alt = ring_join((0,1)*6)
print("alternating control (viable v-words, extensions):", alt[:2])
assert alt[:2] == (0,0)

# Fix the first rainbow quadrilateral by global color permutation.
words = [(0,1,2,3)]
for j in range(1,5):
    words = [z+(mid,end) for z in words for mid in C for end in C
             if len({z[0],z[-1],mid,end}) == 4]
results = [(z,ring_join(z)) for z in words]
print("normalized all-rainbow dodecagon words:", len(words))
print("ring-extension histogram (extensions -> number of normalized words):",
      sorted(Counter(a[1] for z,a in results).items()))
print("total normalized (z,v,t), missing-color ring guard:", sum(a[1] for z,a in results))

survivors = [(z,a[2]) for z,a in results if a[2] is not None]
if survivors and len(witness) == len(opts)**2:
    z,(v,t) = survivors[0]
    print("first common z,v,t:", *(''.join(map(str,x)) for x in (z,v,t)))
    # Check every local witness in all eight orientations on each actual
    # seam, then glue a representative graph and audit every neighborhood.
    checks = 0
    for corners in Q:
        for rot,sign in product(range(4), (1,-1)):
            target = tuple(z[corners[(rot+sign*i)%4]] for i in range(4))
            assert set(target) == set(C)
            for faces,c in witness.values():
                cc = [target[x] for x in c]
                assert tuple(cc[x] for x in rim) == target
                assert min(spectrum(neighbors(faces),cc).values()) >= 3
                checks += 1
    print("cap/position/orientation checks on this same word:", checks)

    faces = [f for f in ring if f != (V[0],0,1)]
    c = list(z+v+t)
    guard(faces,c,(V[0],0,1))
    capfaces,capcolors = witness[(0,2),(0,2)]
    print("identity even/even cap colors, frame vertices 0..8:", capcolors[:9])
    for q in Q:
        ids = dict(zip(rim,q))
        perm = tuple(z[u] for u in q)
        for u,k in enumerate(capcolors):
            if u not in ids:
                ids[u] = len(c)
                c.append(perm[k])
        faces.extend(tuple(ids[x] for x in f) for f in capfaces)
    adj = neighbors(faces)
    incidence = Counter(tuple(sorted(e)) for f in faces for e in combinations(f,2))
    outer = tuple(x for pair in zip(V,T) for x in pair)
    boundary = {tuple(sorted((outer[i-1],outer[i]))) for i in range(10)}
    assert all(n == (1 if e in boundary else 2) for e,n in incidence.items())
    assert boundary <= incidence.keys() and len(c)-len(incidence)+len(faces) == 1
    seen = spectrum(adj,c)
    assert all(seen[u] >= min(3,len(adj[u])) for u in range(len(c)))
    print("assembled even/even example (V,E,bounded faces,seen histogram):",
          len(c), len(incidence), len(faces), sorted(Counter(seen.values()).items()))
```
