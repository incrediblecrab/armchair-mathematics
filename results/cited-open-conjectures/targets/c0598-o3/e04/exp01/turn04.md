```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import reduce
from operator import and_
import numpy as np

# At orders >=19, consider a pinned vertex v for which one component K of
# G-N[v] is an induced subgraph of the Clebsch graph. Do not prescribe the
# bank size or bank edges. Test necessary conditions for K to resist v and
# two mobile cops. This includes the Petersen graph as a possible K.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def connected(A, m):
    if not m:
        return False
    f = seen = m & -m
    while f:
        q = 0
        for u in bits(f):
            q |= A[u]
        f = q & m & ~seen
        seen |= f
    return seen == m

def paths(A, length):
    full = (1 << len(A))-1
    def ext(p, avail):
        if len(p) == length:
            yield p
        else:
            u = p[-1]
            for w in bits(A[u] & avail):
                yield from ext(p+(w,), avail & ~A[u] & ~(1 << w))
    for u in range(len(A)):
        yield from ext((u,), full ^ (1 << u))

def two_win(A, allowed):
    # Robber confined to 'allowed'; mobile cops can use all of A.
    n = len(A)
    D = [a | (1 << i) for i,a in enumerate(A)]
    E = [[allowed & ~(a|b) for b in D] for a in D]
    if any(0 in row for row in E):
        return True
    nb = [tuple(bits(d)) for d in D]
    while True:
        cache = {}
        def replies(m):
            if m not in cache:
                z = 0
                for r in bits(m):
                    z |= D[r]
                cache[m] = z & allowed
            return cache[m]
        R = [[replies(m) for m in row] for row in E]
        U = [[reduce(and_, (row[j] for j in js)) for js in nb] for row in R]
        F = [[E[a][b] & reduce(and_, (U[j][b] for j in nb[a]))
              for b in range(n)] for a in range(n)]
        if any(0 in row for row in F):
            return True
        if E == F:
            return False
        E = F

V = range(16)
dirs = [1,2,4,8,15]
B = [sum(1 << (i ^ d) for d in dirs) for i in V]
full = 65535
assert next(paths(B,6), None) is None

# Group of 1920 translations and direction permutations. Stabilizers below
# are in this known subgroup; no unverified graph hash is used for pruning.
group = []
for pi in permutations(dirs):
    L = [0]*16
    for i in range(1,16):
        b = i & -i
        L[i] = L[i-b] ^ pi[b.bit_length()-1]
    group.extend([tuple(t ^ x for x in L) for t in V])
assert len(set(group)) == 1920
P = np.array(group,dtype=np.uint16)
lo = np.zeros((len(P),256),dtype=np.uint16)
hi = lo.copy()
for i in range(1,256):
    b = i & -i
    j = b.bit_length()-1
    lo[:,i] = lo[:,i-b] | (np.uint16(1) << P[:,j])
    hi[:,i] = hi[:,i-b] | (np.uint16(1) << P[:,j+8])

# Precompute predicates on the non-neighbors F of a bank vertex x.
# A rooted P6 of the form v-x-t-a-b-c exists if T=N(x) intersect K
# contains the initial t of a core P4 whose other three vertices lie in F.
ban = np.zeros(65536,dtype=np.uint16)
for t,a,b,c in paths(B,4):
    ban[(1<<a)|(1<<b)|(1<<c)] |= 1 << t
hole = np.zeros(65536,dtype=np.uint8)
for k in (4,5,6):
    for S in combinations(V,k):
        m = sum(1 << x for x in S)
        if all((B[x]&m).bit_count()==2 for x in S) and connected(B,m):
            hole[m] = 1
for col in (ban,hole):
    for j in V:
        table = col.reshape(-1,2,1<<j)
        table[:,1,:] |= table[:,0,:]

# All induced P6 patterns using x and five core vertices, including
# patterns in which x is internal. Record positive and negative traces.
ij = list(combinations(range(5),2))
forbid = defaultdict(set)
for p in permutations(range(6)):
    if p[0] < p[-1]:
        edges = {tuple(sorted(ab)) for ab in zip(p,p[1:])}
        key = sum(1<<j for j,ab in enumerate(ij) if ab in edges)
        forbid[key].add(sum(1<<i for i in range(5) if (i,5) in edges))
cubes = []
for S in combinations(V,5):
    m = sum(1 << x for x in S)
    key = sum(((B[S[a]]>>S[b])&1)<<j for j,(a,b) in enumerate(ij))
    for pattern in forbid[key]:
        pos = sum(1 << S[j] for j in bits(pattern))
        cubes.append((m,pos))
assert len(cubes) == 2880

def project(K):
    vs = list(bits(K))
    def proj(m):
        return sum(((m >> v) & 1) << i for i,v in enumerate(vs))
    return [proj(B[v]) for v in vs], proj

visited = np.zeros(65536,dtype=bool)
counts = defaultdict(Counter)
viable = []
for K in range(1,65536):
    if visited[K]:
        continue
    orbit = lo[:,K&255] | hi[:,K>>8]
    visited[orbit] = True
    if not connected(B,K):
        continue
    n = K.bit_count()
    row = counts[n]
    row["connected_core_orbits"] += 1
    A,proj = project(K)
    playable = (1<<n)-1
    if two_win(A,playable):
        continue
    row["two_cop_losing_core_orbits"] += 1
    stab = np.flatnonzero(orbit == K)
    applicable = [(s,p) for s,p in cubes if not s & ~K]
    seen = set()
    admissible = []
    F = (K-1)&K
    while F:
        T = K ^ F
        if T not in seen and hole[F] and not (int(ban[F]) & T):
            O = set(map(int,lo[stab,T&255] | hi[stab,T>>8]))
            seen.update(O)
            row["hole_and_rooted_path_trace_orbits"] += 1
            if not any((T & s) == p for s,p in applicable):
                row["P6_free_rooted_trace_orbits"] += 1
                t = proj(T)
                Ax = [a | (((t>>i)&1)<<n) for i,a in enumerate(A)] + [t]
                if not two_win(Ax,playable):
                    row["two_mobile_evasive_trace_orbits"] += 1
                    admissible.append((min(O),len(O)))
        F = (F-1)&K
    if admissible:
        row["cores_with_evasive_trace"] += 1
        viable.append((K,n,admissible))

for n,row in sorted(counts.items()):
    print("CORE_ORDER",n,dict(row))
print("TOTAL",dict(sum(counts.values(),Counter())))
print("VIABLE_(Clebsch_vertex_mask,order,nonempty_trace_mask_and_orbit_size)",
      viable[:80],"number_of_core_representatives",len(viable))
petersen = full & ~(B[0]|1)
assert petersen.bit_count()==10
A,_ = project(petersen)
assert all(a.bit_count()==3 for a in A) and not two_win(A,1023)
print("PETERSEN_mask",petersen,
      "representative",int((lo[:,petersen&255]|hi[:,petersen>>8]).min()),
      "entire_Clebsch_mask",full)
```
