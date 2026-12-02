```python
from itertools import combinations, permutations
from collections import Counter
from math import comb
from time import monotonic
import hashlib
import numpy as np
from pysat.solvers import Minisat22, Glucose4

# Self-contained: no files from earlier runs are needed.
start = monotonic()
V = list(combinations(range(5), 2))
E = tuple((u,v) for u,v in combinations(range(10), 2) if set(V[u]).isdisjoint(V[v]))
A = [tuple(V.index(tuple(sorted((p[a],p[b])))) for a,b in V)
     for p in permutations(range(5))]

def image(F,p):
    return tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in F))

remaining = {F for F in combinations(E,2) if len(set(F[0]+F[1])) == 4}
types, states, lookup = [], [], {}
while remaining:
    F = min(remaining)
    orb = {image(F,p) for p in A}
    remaining -= orb
    stab = [p for p in A if image(F,p) == F]
    t = len(types)
    types.append((F,len(orb),len(stab)))
    for ports in permutations(F[0]+F[1]):
        if (t,ports) not in lookup:
            s = len(states)
            states.append((t,ports))
            for p in stab:
                lookup[t,tuple(p[a] for a in ports)] = s

S = len(states)
assert S == 15 and [x[1] for x in types] == [15,60]
assert Counter(t for t,_ in states) == {0:3,1:12}

k, n = 6, 60
N = [tuple(j for j in range(k) if j not in (i,i^1)) for i in range(k)]
links = [(i,j,a,N[j].index(i)) for i in range(k) for a,j in enumerate(N[i]) if i<j]
G = [p for p in permutations(range(k)) if all(p[i^1] == (p[i]^1) for i in range(k))]
assert len(G) == 48 and len(links) == 12

# Burnside check independent of the orbit-marking loop. On a vertex cycle
# of length L, its root state must be fixed by p^L on the four neighbours.
burn = Counter()
for p in G:
    unseen = set(range(k))
    poly = Counter({0:1})
    while unseen:
        root = min(unseen)
        i, L = root, 0
        q = tuple(range(k))
        while i in unseen:
            unseen.remove(i)
            i = p[i]
            L += 1
            q = tuple(p[x] for x in q)
        assert i == root
        order = sorted(range(4),key=lambda a:q[N[root][a]])
        fixed = Counter(t*L for s,(t,ports) in enumerate(states)
                        if lookup[t,tuple(ports[a] for a in order)] == s)
        new = Counter()
        for h,x in poly.items():
            for j,y in fixed.items():
                new[h+j] += x*y
        poly = new
    burn.update(poly)
assert all(x % len(G) == 0 for x in burn.values())
expected = [burn[h]//len(G) for h in range(k+1)]
print("Octahedral orbit census predicted by Burnside:",expected,"total",sum(expected),flush=True)

T = np.empty((k,S,len(G)),dtype=np.int64)
for b,p in enumerate(G):
    for i in range(k):
        order = sorted(range(4),key=lambda a:p[N[i][a]])
        for s,(t,ports) in enumerate(states):
            T[i,s,b] = lookup[t,tuple(ports[a] for a in order)] * S**p[i]

def representatives():
    seen = bytearray(S**k)
    flags = np.frombuffer(seen,dtype=np.uint8)
    z = seen.find(b'\0')
    while z >= 0:
        q, ss = z, []
        for i in range(k):
            q,s = divmod(q,S)
            ss.append(s)
        images = T[0,ss[0]].copy()
        for i in range(1,k):
            images += T[i,ss[i]]
        weight = len(G)//int(np.count_nonzero(images==z))
        flags[images] = 1
        yield z,ss,weight
        z = seen.find(b'\0',z+1)

inner = {}
for i in range(k):
    for t,(F,_,_) in enumerate(types):
        rows = [[] for _ in range(10)]
        for a,b in E:
            if (a,b) not in F:
                rows[a].append(10*i+b)
                rows[b].append(10*i+a)
        inner[i,t] = rows

def graph(ss):
    adj = [row.copy() for i,s in enumerate(ss) for row in inner[i,states[s][0]]]
    for i,j,a,b in links:
        u,v = 10*i+states[ss[i]][1][a],10*j+states[ss[j]][1][b]
        adj[u].append(v)
        adj[v].append(u)
    return adj

X = [tuple(4*v+c+1 for c in range(4)) for v in range(n)]
exact = [cl for row in X for cl in (row,*[(-a,-b) for a,b in combinations(row,2)])]
conf = [[[
    tuple((-X[v][c],-X[w][c]) for c in cs)
    for w in range(n)] for v in range(n)] for cs in [(0,1,2,3),(2,3),(3,)]]
bit = [1<<v for v in range(n)]
up = [(1<<n)-(2<<v) for v in range(n)]

def full_cnf(adj):
    # Closed BFS balls on the assembled graph; adjacent closed balls include
    # their common starting vertex, so taking their union expands by one step.
    b1 = [bit[v]|bit[i]|bit[j]|bit[l] for v,(i,j,l) in enumerate(adj)]
    b2 = [b1[i]|b1[j]|b1[l] for i,j,l in adj]
    b3 = [b2[i]|b2[j]|b2[l] for i,j,l in adj]
    cnf = exact.copy()
    for v in range(n):
        for d,layer in enumerate((b1[v],b2[v]^b1[v],b3[v]^b2[v])):
            table = conf[d][v]
            mask = layer & up[v]
            while mask:
                one = mask & -mask
                cnf.extend(table[one.bit_length()-1])
                mask ^= one
    return cnf

def check_model(adj,model):
    col = [-1]*n
    for x in model:
        if x>0:
            v,c = divmod(x-1,4)
            assert col[v] == -1
            col[v] = c
    assert -1 not in col
    # Independent of the BFS masks and CNF: check walks of each required length.
    for v,c in enumerate(col):
        for a in adj[v]:
            assert col[a] != c
            if c>=2:
                for b in adj[a]:
                    if b!=v:
                        assert col[b] != c
                        if c==3:
                            for l in adj[b]:
                                assert l==v or col[l]!=c
    return col

def check_drup(cnf,proof):
    # Ignoring deletions preserves RUP validity against the larger clause set.
    db = [tuple(c) for c in cnf]
    additions = 0
    for line in proof:
        if line.startswith("d"):
            continue
        nums = list(map(int,line.split()))
        assert nums and nums[-1] == 0
        cl = nums[:-1]
        units = {-x for x in cl}
        conflict = any(-x in units for x in units)
        while not conflict:
            size = len(units)
            for c in db:
                if any(x in units for x in c):
                    continue
                left = [x for x in c if -x not in units]
                if not left:
                    conflict = True
                    break
                if len(left)==1:
                    units.add(left[0])
            if not conflict and len(units)==size:
                raise ValueError(f"non-RUP addition {additions+1}: {cl}")
        additions += 1
        if not cl:
            return additions
        db.append(tuple(cl))
    raise ValueError("No checked empty clause")

counts, weights, dc = [0]*7, [0]*7, Counter()
example = None
for done,(z,ss,weight) in enumerate(representatives(),1):
    adj = graph(ss)
    cnf = full_cnf(adj)
    with Minisat22(bootstrap_with=cnf) as sat:
        ok = sat.solve()
        if ok:
            col = check_model(adj,sat.get_model())
    if not ok:
        edges = [(v,w) for v,ns in enumerate(adj) for w in ns if v<w]
        print("UNSAT candidate:",z,ss,[states[s] for s in ss],"edges",edges,flush=True)
        with Glucose4(bootstrap_with=cnf,with_proof=True) as g:
            assert not g.solve()
            proof = g.get_proof()
        print("Checked RUP additions through empty clause:",check_drup(cnf,proof),
              "proof SHA256:",hashlib.sha256(('\n'.join(proof)+'\n').encode()).hexdigest(),
              "clauses:",len(cnf),flush=True)
        break
    h = sum(states[s][0] for s in ss)
    counts[h] += 1
    weights[h] += weight
    dc[col.count(3)] += 1
    if h==3 and example is None:
        word = ''.join("ABCD"[c] for c in col)
        example = (z,[states[s] for s in ss],len(cnf),
                   ' '.join(word[i:i+10] for i in range(0,n,10)))
    if done%25000==0:
        print("Checked SAT:",done,"last code",z,"orbits",counts,"weights",weights,
              "D counts",sorted(dc.items()),"seconds",round(monotonic()-start,1),flush=True)
else:
    assert counts == expected
    assert weights == [comb(k,h)*3**(k-h)*12**h for h in range(k+1)]
    assert sum(weights) == 15**6 and sum(dc.values()) == sum(expected)
    print("ALL SAT. Counts by #type-1:",counts,"total",sum(counts))
    print("Labelled weights:",weights,"total",sum(weights))
    print("Witness D-counts (not minima):",sorted(dc.items()))
    print("Mixed example (code, local types/ports, clauses, colouring):",example)
print("Seconds:",round(monotonic()-start,2),flush=True)
```
