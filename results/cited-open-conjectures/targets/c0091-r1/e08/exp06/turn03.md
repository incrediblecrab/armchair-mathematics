```python
from itertools import permutations, product, combinations
from collections import defaultdict
from pysat.solvers import Solver

P = list(permutations(range(4)))
arc = list(permutations(range(4), 2))  # (inside, outside)
aid = {a:i for i,a in enumerate(arc)}
rev = [aid[y,x] for x,y in arc]

def normal(row):
    seen = {}
    return tuple(seen.setdefault(c, len(seen)) for i in row for c in arc[i])

canon = {s:normal(s) for s in product(range(12), repeat=4)}
reps = sorted(set(canon.values()))
def row_of(r):
    return tuple(aid[r[i:i+2]] for i in range(0,8,2))
ptype = {r:min(canon[tuple(row_of(r)[i] for i in p)] for p in P) for r in reps}

spec = [
    ([(0,1,8),(3,9,5,10),(6,7,11)],[(0,6),(1,2,3),(2,4,5),(4,7)],(11,8,10,9)),
    ([(0,1,6),(0,1,8,2,9,4),(3,5,7,10)],[(2,3),(4,11,5),(6,7)],(10,8,9,11)),
    ([(0,6,1,7),(3,8,5,9)],[(0,4,2,1),(2,3),(4,5)],(9,8,7,6))
]

# Independently compute seed projections using SAT, with one exterior
# placeholder per port. Only original vertices get neighbourhood clauses.
def seed_sat(spec):
    cycles, paths, ports = spec
    n = 1+max(max(w) for w in cycles+paths)
    edges = {tuple(sorted(e)) for w in paths+[c+(c[0],) for c in cycles]
             for e in zip(w,w[1:])}
    edges.update((v,n+i) for i,v in enumerate(ports))
    adj = [[] for _ in range(n+4)]
    for u,v in edges:
        adj[u].append(v); adj[v].append(u)
    def lit(v,c): return 1+4*v+c
    cnf = []
    for v in range(n+4):
        cnf.append([lit(v,c) for c in range(4)])
        cnf.extend([-lit(v,c),-lit(v,d)] for c,d in combinations(range(4),2))
    for u,v in edges:
        cnf.extend([-lit(u,c),-lit(v,c)] for c in range(4))
    for v in range(n):
        assert len(adj[v])==3
        for cs in product(range(4),repeat=3):
            if len(set(cs))!=2:
                cnf.append([-lit(w,c) for w,c in zip(adj[v],cs)])
    boundary = [w for i,v in enumerate(ports) for w in (v,n+i)]
    with Solver(name='g3', bootstrap_with=cnf) as sol:
        return {r for r in reps if sol.solve(assumptions=[lit(v,c) for v,c in zip(boundary,r)])}

tables = [seed_sat(s) for s in spec]
common = set.intersection(*tables)
badtypes = {ptype[r] for r in reps if r not in common}
classes = defaultdict(set)
for s,r in canon.items():
    if ptype[r] not in badtypes:
        classes[ptype[r]].add(s)
K = sorted(classes)
def fmt(k): return ''.join(map(str,k))
print("SAT seed sizes (palette orbits, labelled rows):",
      [(len(t),sum(r in t for r in canon.values())) for t in tables])
print("port-symmetric intersection (type, labelled rows):",
      [(fmt(k),len(classes[k])) for k in K], flush=True)

# Scalar join independent of the tensor contraction. A half uses two
# children glued on their first ports. Its key is the four crossing arcs;
# its mask records the two exposed arcs. T is invariant under port order.
def half(T):
    buckets = [[] for _ in arc]
    for ab,ac,ad,ae in T:
        buckets[ab].append((ac,ad,ae))
    H = {}
    for ab,ac,ad,ae in T:
        for bc,bd,be in buckets[rev[ab]]:
            k = (ac,ad,bc,bd)
            H[k] = H.get(k,0) | 1 << (12*ae+be)
    return H

def join4(T):
    H = half(T)
    out = [0]*144
    for (ac,ad,bc,bd),left in H.items():
        right = H.get((rev[ac],rev[bc],rev[ad],rev[bd]),0)
        if right:
            while left:
                bit = left & -left
                out[bit.bit_length()-1] |= right
                left -= bit
    return out

def joined_size(T):
    return sum(m.bit_count() for m in join4(T))

def rows(keys):
    return set().union(*(classes[k] for k in keys))

U = rows(K)
size = joined_size(U)
print("independent scalar K4 projection:",size,"of",12**4,flush=True)
assert size == 12**4

# Search small certificates first, favouring fewer labelled input rows.
short = None
for n in range(1,min(3,len(K))+1):
    for ks in sorted(combinations(K,n),key=lambda ks:sum(len(classes[k]) for k in ks)):
        if joined_size(rows(ks))==12**4:
            short = list(ks)
            break
    if short is not None: break
if short is None:
    short = K.copy()
    for k in sorted(K,key=lambda k:-len(classes[k])):
        trial = [q for q in short if q!=k]
        if trial and joined_size(rows(trial))==12**4: short=trial

T = rows(short)
out = join4(T)
def can_close(s):
    a,b,c,d = (rev[z] for z in s)
    return bool(out[12*a+b] & (1 << (12*c+d)))
print("sufficient types:",[fmt(k) for k in short],"input rows:",len(T),
      "K4 output:",sum(m.bit_count() for m in out))
print("compatible fifth-site rows from certificate:",sum(map(can_close,T)),"of",len(T))
```
