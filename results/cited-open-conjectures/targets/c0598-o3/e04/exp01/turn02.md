```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
import numpy as np
from pysat.card import CardEnc
from pysat.solvers import Minisat22

# Exact SAT branch for stronger warm starts: keep an induced Clebsch graph,
# and initially allow at most one optional false twin of each core vertex.
# Separately compute the exact trace domain for subsequently freeing those edges.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def paths(A, k):
    full = (1 << len(A)) - 1
    def ext(p, avail):
        if len(p) == k:
            if p[0] < p[-1]:
                yield p
            return
        u = p[-1]
        for v in bits(A[u] & avail):
            yield from ext(p + (v,), avail & ~A[u] & ~(1 << v))
    for u in range(len(A)):
        yield from ext((u,), full ^ (1 << u))

def evasion(A, k):
    n = len(A)
    full = (1 << n) - 1
    D = [a | (1 << i) for i,a in enumerate(A)]
    nb = [list(bits(d)) for d in D]
    E = np.full((n,) * k, full, dtype=np.uint32)
    for i in range(k):
        shape = [1] * k
        shape[i] = n
        E &= np.array([full ^ d for d in D], dtype=np.uint32).reshape(shape)
    ix = tuple(np.array(x) for x in zip(*combinations_with_replacement(range(n),k)))
    history = []
    while True:
        canonical = E[ix]
        history.append(sum(int(x).bit_count() for x in canonical))
        R = np.zeros_like(E)
        for v,d in enumerate(D):
            R |= np.where(E & np.uint32(1 << v), np.uint32(d), np.uint32(0))
        for i in range(k):
            T = np.moveaxis(R,i,0)
            U = np.empty_like(T)
            for u,vs in enumerate(nb):
                U[u] = np.bitwise_and.reduce(T[vs],axis=0)
            R = np.moveaxis(U,0,i)
        new = E & R
        if np.array_equal(new,E):
            return history, len(canonical), int(np.count_nonzero(canonical))
        E = new

def connected(A, m):
    if not m:
        return False
    seen = f = m & -m
    while f:
        q = 0
        for v in bits(f):
            q |= A[v]
        f = q & m & ~seen
        seen |= f
    return seen == m

dirs = [1,2,4,8,15]
B = [sum(1 << (u ^ d) for d in dirs) for u in range(16)]
D = [a | (1 << i) for i,a in enumerate(B)]
full = 65535
edges = [(u,v) for u,v in combinations(range(16),2) if B[u] >> v & 1]
def graph(mask):
    proj = list(range(16)) + list(bits(mask))
    return [sum(1 << j for j,v in enumerate(proj) if B[u] >> v & 1) for u in proj]

p5 = [sum(1 << v for v in p) for p in paths(B,5)]
assert all(any(not (d & p) for p in p5) for d in D)
assert all(D[u] | D[v] | D[w] != full for u,v,w in combinations(range(16),3))
allhost = graph(full)
assert next(paths(allhost,6),None) is None
print("core_P5s",len(p5),"min_per_guard",min(sum(not(d&p) for p in p5) for d in D),
      "pinned_P5_and_avoider",next((p,v) for p in paths(B,5) for v in range(16)
                                    if not (sum(1<<x for x in p)&D[v])),
      "32_vertex_host_P6s",0,flush=True)

# For an adjacent guard pair the outside core is exactly three disjoint
# edges. Its independent blow-up has a hole iff some edge has both ends
# doubled. For a nonedge a core C6 already survives. Two guards of the
# same type are weaker than guards on that type and a neighboring type.
requirements = []
pair_shapes = Counter()
for u,v in combinations(range(16),2):
    rest = full & ~(D[u] | D[v])
    deg = sorted((B[w] & rest).bit_count() for w in bits(rest))
    if B[u] >> v & 1:
        assert deg == [1]*6
        requirements.append([i for i,(a,b) in enumerate(edges)
                             if (rest>>a)&(rest>>b)&1])
        assert len(requirements[-1]) == 3
        pair_shapes["3K2"] += 1
    else:
        assert deg == [2]*6 and connected(B,rest)
        pair_shapes["C6"] += 1
print("core_pair_shapes",dict(pair_shapes),flush=True)

# Generators of translations and permutations of the five edge directions.
gens = [[x ^ d for x in range(16)] for d in dirs[:4]]
for i in range(4):
    image = dirs[:]
    image[i],image[i+1] = image[i+1],image[i]
    p = []
    for x in range(16):
        z = 0
        for j in bits(x):
            z ^= image[j]
        p.append(z)
    gens.append(p)
assert all(all((p[u],p[v]) in edges or (p[v],p[u]) in edges for u,v in edges) for p in gens)
tables = [([sum(1 << p[i] for i in bits(m)) for m in range(256)],
           [sum(1 << p[8+i] for i in bits(m)) for m in range(256)]) for p in gens]
def orbit(m):
    seen = {m}
    q = [m]
    for x in q:
        for lo,hi in tables:
            y = lo[x & 255] | hi[x >> 8]
            if y not in seen:
                seen.add(y)
                q.append(y)
    return seen

base = []
for i,(u,v) in enumerate(edges):
    z = 17 + i
    base += [[-z,u+1],[-z,v+1],[z,-u-1,-v-1]]
base += [[17+i for i in req] for req in requirements]
minimum = None
for n in range(19,33):
    cnf = CardEnc.equals(list(range(1,17)),bound=n-16,top_id=16+len(edges))
    labelled = classes = 0
    rounds = Counter()
    with Minisat22(bootstrap_with=base + cnf.clauses) as s:
        while s.solve():
            model = s.get_model()
            mask = sum(1 << i for i in range(16) if model[i] > 0)
            orb = orbit(mask)
            for m in orb:
                s.add_clause([-(i+1) if m>>i&1 else i+1 for i in range(16)])
            A = graph(mask)
            h,opens,covered = evasion(A,3)
            assert covered == 0
            labelled += len(orb)
            classes += 1
            rounds[len(h)-1] += 1
            if minimum is None:
                minimum = n
                h2,opens2,covered2 = evasion(A,2)
                assert covered2 == opens2
                print("FIRST_SURVIVOR",n,"double_vertices",list(bits(mask)),
                      "P6",sum(1 for _ in paths(A,6)),"2cop",h2,covered2,opens2,
                      "3cop",h,covered,opens,flush=True)
    print("OPTIONAL_TWIN_BRANCH_EXHAUSTED",n,"labelled",labelled,
          "symmetry_orbits",classes,"3cop_deletion_rounds",dict(rounds),flush=True)

# Unrestricted one-new-vertex types. A P6 using that vertex must use five
# specific core vertices. Exclude precisely its trace subcube on those five.
valid = np.ones((2,)*16,dtype=bool)
cubes = 0
for T in combinations(range(16),5):
    rows = [sum(1 << j for j,w in enumerate(T) if B[v] >> w & 1) for v in T]
    for m in range(32):
        if m.bit_count() not in (1,2):
            continue
        Q = [a | (((m>>i)&1)<<5) for i,a in enumerate(rows)] + [m]
        if sorted(a.bit_count() for a in Q) != [1,1,2,2,2,2] or not connected(Q,63):
            continue
        idx = [slice(None)]*16
        for j,v in enumerate(T):
            idx[15-v] = (m>>j)&1
        valid[tuple(idx)] = False
        cubes += 1
domain = set(map(int,np.flatnonzero(valid.ravel())))
reps = []
todo = domain.copy()
while todo:
    m = min(todo)
    O = orbit(m)
    assert O <= todo
    todo -= O
    reps.append((m,len(O)))
    assert next(paths([a | (((m>>i)&1)<<16) for i,a in enumerate(B)] + [m],6),None) is None
print("UNRESTRICTED_CLEBSCH_EXTENSION_TRACE_DOMAIN","forbidden_5_coordinate_cubes",cubes,
      "allowed",len(domain),"by_weight",dict(sorted(Counter(m.bit_count() for m in domain).items())),
      "orbits",len(reps),"representatives_(mask,size)",reps,flush=True)
```
