```python
from itertools import combinations, permutations
from time import monotonic
from collections import Counter
import hashlib
import numpy as np
import networkx as nx
from pysat.solvers import Minisat22

start = monotonic()
def cycle(v):
    return list(zip(v, v[1:] + v[:1]))

# Bit i = 0 follows E[i]; bit i = 1 reverses it.
E = (cycle([0,1,6,2,8,3,5]) + cycle([9,10,11,12,13]) +
     [(0,4),(4,2),(1,7),(7,3)] + [(4+i,9+i) for i in range(5)])
H = nx.Graph(E)
assert len(H) == 14 and len(E) == H.number_of_edges() == 21
assert nx.is_connected(H) and all(d == 3 for _, d in H.degree())
inc = [[i for i,e in enumerate(E) if u in e] for u in range(14)]
FULL = (1 << 21) - 1
def X(v,k):
    return 1 + 4*v + k

common = []
for v in range(70):
    common.append([X(v,k) for k in range(4)])
    common.extend([-X(v,i),-X(v,j)] for i,j in combinations(range(4),2))

# Compile the clauses and actual neighbours separately for each oriented star.
bad = [(k,k,k) for k in range(4)] + list(permutations(range(4),3))
stars = {}
for u in range(14):
    for q in range(8):
        rows, clauses = [], []
        for t in range(5):
            v = 5*u+t
            row = []
            for j,i in enumerate(inc[u]):
                a,b = E[i]
                if (q >> j) & 1:
                    a,b = b,a
                w = 5*b+(t+1)%5 if a == u else 5*a+(t-1)%5
                row.append(w)
                if v < w:
                    clauses.extend([-X(v,k),-X(w,k)] for k in range(4))
            a,b,c = row
            clauses.extend([-X(a,i),-X(b,j),-X(c,k)] for i,j,k in bad)
            rows.append(tuple(row))
        stars[u,q] = rows, clauses

def instantiate(m):
    ns, cnf = [], common.copy()
    for u,ids in enumerate(inc):
        q = sum(((m >> i) & 1) << j for j,i in enumerate(ids))
        rows, clauses = stars[u,q]
        ns.extend(rows)
        cnf.extend(clauses)
    # Only palette renaming: the ends of this edge necessarily differ.
    cnf.extend([[X(0,0)], [X(ns[0][0],1)]])
    return ns, cnf

def verify(m, ns, col):
    # Rebuild all edges directly from the mask, independently of the star tables.
    nbr = [set() for _ in range(70)]
    for i,(u,v) in enumerate(E):
        if (m >> i) & 1:
            u,v = v,u
        for t in range(5):
            a,b = 5*u+t,5*v+(t+1)%5
            nbr[a].add(b)
            nbr[b].add(a)
    for v,n in enumerate(nbr):
        assert len(n) == 3 and v not in n and n == set(ns[v])
        assert col[v] not in {col[w] for w in n}
        assert len({col[w] for w in n}) == 2
        assert {w%5 for w in n} == {(v%5-1)%5,(v%5+1)%5}

def solve(m):
    ns, cnf = instantiate(m)
    with Minisat22(bootstrap_with=cnf) as s:
        s.conf_budget(60000)
        ans = s.solve_limited()
        if ans is not True:
            return ans, None
        pos = set(x for x in s.get_model() if x > 0)
        col = [next(k for k in range(4) if X(v,k) in pos) for v in range(70)]
    verify(m, ns, col)
    return True, ''.join(map(str,col))

first = [(3*a << 12) | (3*b << 14) | (s << 16)
         for a in range(2) for b in range(2) for s in range(32)]
tested = {}
for m in first:
    ans, witness = solve(m)
    tested[m] = ans
    if m == 0:
        print("mask 0 witness (5*u+t order):", witness, flush=True)
    if ans is False:
        print("UNSAT candidate, needs checked proof:",m,"edge order",E,flush=True)
        break
print("first batch",Counter(tested.values()),"seconds",round(monotonic()-start,2),flush=True)

if False not in tested.values():
    masks = np.arange(1<<21,dtype=np.uint32)
    keep = np.ones(len(masks),dtype=bool)
    for u,ids in enumerate(inc):
        allbits = sum(1<<i for i in ids)
        out = sum(1<<i for i in ids if E[i][1] == u)
        p = masks & allbits
        keep &= (p != out) & (p != (out ^ allbits))
    valid = masks[keep].tolist()
    validset = set(valid)
    assert set(first) <= validset

    idx = {tuple(sorted(e)):i for i,e in enumerate(E)}
    actions = []
    for f in nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter():
        dest,flip = [],0
        for u,v in E:
            a,b = f[u],f[v]
            j = idx[tuple(sorted((a,b)))]
            dest.append(1<<j)
            if E[j] != (a,b):
                flip |= 1<<j
        tables = []
        for off in (0,8,16):
            d = dest[off:off+8]
            tables.append([sum(z for i,z in enumerate(d) if (b>>i)&1)
                           for b in range(1<<len(d))])
        actions.append((flip,*tables))

    owner, sizes = {},{}
    for m in valid:
        if m in owner:
            continue
        orb = set()
        for flip,A,B,C in actions:
            n = flip ^ A[m&255] ^ B[(m>>8)&255] ^ C[m>>16]
            orb.update((n,FULL^n))
        assert orb <= validset and min(orb) == m
        owner.update((n,m) for n in orb)
        sizes[m] = len(orb)
    assert len(owner) == len(valid)
    print("base automorphisms",len(actions),"valid masks",len(valid),
          "orbits",len(sizes),"orbit size histogram",dict(Counter(sizes.values())),
          "first-batch orbits",len({owner[m] for m in first}),flush=True)

    def connected(m):
        # The reachable sheet differences form a subgroup of Z/5.
        # It is nontrivial iff a base edge contradicts tree potentials.
        h = {0:0}
        queue = [0]
        for u in queue:
            for i in inc[u]:
                a,b = E[i]
                if (m>>i)&1:
                    a,b = b,a
                v,delta = (b,1) if u==a else (a,-1)
                z = (h[u]+delta)%5
                if v not in h:
                    h[v] = z
                    queue.append(v)
                elif h[v] != z:
                    return True
        assert len(h) == 14
        return False

    reps = [m for m in sorted(sizes) if connected(m)]
    assert {owner[m] for m in first} <= set(reps)
    print("connected orbits",len(reps),"connected labelled",sum(sizes[m] for m in reps),
          "edge order",E,flush=True)
    # Solve every connected representative, even if a different member of the
    # orbit was checked above, so all certificates use canonical mask labels.
    digest = hashlib.sha256()
    unknown, hit = [],None
    sat_orbits = sat_labelled = processed = 0
    for j,m in enumerate(reps):
        if monotonic()-start > 265:
            break
        ans, w = solve(m)
        processed = j+1
        if ans is False:
            hit = m
            print("UNSAT candidate, needs checked proof:",m,flush=True)
            break
        if ans is None:
            unknown.append(m)
        else:
            sat_orbits += 1
            sat_labelled += sizes[m]
            digest.update(f"{m}:{w}\n".encode("ascii"))
        if processed % 2000 == 0:
            print("processed",processed,"unknown",len(unknown),
                  "seconds",round(monotonic()-start,1),flush=True)
    print("processed",processed,"of",len(reps),"verified SAT orbits",sat_orbits,
          "represented labelled",sat_labelled,"unchecked beyond index",processed,
          "unknown masks",unknown,"UNSAT candidate",hit,
          "SAT witness digest",digest.hexdigest(),"seconds",round(monotonic()-start,2))
```
