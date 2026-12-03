```python
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pysat.solvers import Glucose4

def edge(u, v):
    return (min(u, v), max(u, v))

# Petersen outer path 0-1-2-3, inner path 5-7-4-6, and four spokes.
# Restoring x adjacent to 0,3 and y adjacent to 5,6 and adding xy gives Petersen.
B = [(0,1),(1,2),(2,3),(5,7),(4,7),(4,6),(0,4),(1,5),(2,6),(3,7)]
L1, L2, R1, R2 = 0, 3, 5, 6
def connector(i):
    return 9*i + 8

def expand(lengths, matching=None):
    n = sum(lengths)
    E = []
    start = 0
    for k in lengths:
        for j in range(k):
            i, h = start+j, start+(j-1)%k
            E.extend(edge(9*i+a, 9*i+b) for a,b in B)
            E.extend([edge(9*h+R1, connector(i)), edge(connector(i), 9*i+L1),
                      edge(9*h+R2, 9*i+L2)])
        start += k
    if matching is None:
        E.extend(edge(connector(i), 9*n+i) for i in range(n))
    else:
        E.extend(edge(connector(i), connector(j)) for i,j in matching)
    deg = Counter(v for e in E for v in e)
    assert len(set(E)) == len(E) and all(a < b for a,b in E)
    assert all(deg[v] == 3 for v in range(9*n))
    assert len(deg) == (10*n if matching is None else 9*n)
    return sorted(E)

def var(i,c):
    return 6*i+c+1

def encode(E):
    inc = defaultdict(set)
    for i,(u,v) in enumerate(E):
        inc[u].add(i)
        inc[v].add(i)
    adj = [(inc[u] | inc[v]) - {i} for i,(u,v) in enumerate(E)]
    clauses = []
    for i,A in enumerate(adj):
        row = [var(i,c) for c in range(6)]
        clauses.append(row)
        clauses.extend([-a,-b] for a,b in combinations(row,2))
        within2 = A.union(*(adj[j] for j in A))
        for j in sorted(within2):
            if j > i:
                for c in range(0 if j in A else 2, 6):
                    clauses.append([-var(i,c),-var(j,c)])
    return clauses

# Independent verifier: no line-graph data or CNF clauses are used.
def verify(E, C):
    assert len(C) == len(E) and all(0 <= c < 6 for c in C)
    for c in range(6):
        F = [e for e,d in zip(E,C) if d == c]
        U = {v for e in F for v in e}
        assert len(U) == 2*len(F)
        if c >= 2:
            assert sum(a in U and b in U for a,b in E) == len(F)

def model(S,E):
    pos = set(x for x in S.get_model() if x > 0)
    C = []
    for i in range(len(E)):
        c, = [c for c in range(6) if var(i,c) in pos]
        C.append(c)
    verify(E,C)
    return C

def digits(C):
    return ''.join(map(str,C))

# Independent dihedral actions on the two indexed pentagons.
D5 = [tuple((a+s*i)%5 for i in range(5)) for a in range(5) for s in (-1,1)]
pent = defaultdict(list)
for p in permutations(range(5)):
    key = min(tuple(b[p[a[i]]] for i in range(5)) for a,b in product(D5,repeat=2))
    pent[key].append(tuple((i,5+p[i]) for i in range(5)))
assert sum(map(len,pent.values())) == 120

# D3 = S3 on each triangle. After contraction, pair multiplicities
# determine the marked base up to permutations of the four triangles.
def tri_match(rem):
    if not rem:
        yield ()
        return
    u = rem[0]
    for j,v in enumerate(rem[1:],1):
        if u//3 != v//3:
            for tail in tri_match(rem[1:j]+rem[j+1:]):
                yield ((u,v),)+tail

tri = defaultdict(list)
disconnected = 0
pairs = list(combinations(range(4),2))
P4 = list(permutations(range(4)))
for M in tri_match(tuple(range(12))):
    w = Counter(edge(a//3,b//3) for a,b in M)
    seen = {0}
    for _ in range(3):
        seen |= {v for u in seen for v in range(4) if w[edge(u,v)]}
    if len(seen) != 4:
        disconnected += 1
        continue
    key = min(tuple(w[edge(p[a],p[b])] for a,b in pairs) for p in P4)
    tri[key].append(M)

families = [((5,5),pent), ((3,3,3,3),tri)]
print("triangle matchings discarded as disconnected:", disconnected)
for lengths,orbits in families:
    print("base",lengths,"orbits and labeled sizes:",
          [(key,len(ms)) for key,ms in sorted(orbits.items())],flush=True)
    for key,ms in sorted(orbits.items()):
        M = ms[0]
        E = expand(lengths,M)
        clauses = encode(E)
        with Glucose4(bootstrap_with=clauses) as S:
            if not S.solve():  # No assumptions, units, or color symmetry breaking.
                print("UNRESTRICTED UNSAT needing independent proof check:",
                      lengths,M,"edge list:",E,flush=True)
                raise SystemExit
            C = model(S,E)
        print("unrestricted SAT",key,"M",M,"edges",len(E),"clauses",len(clauses),
              "lex coloring",digits(C),flush=True)

# Test every binary prescription, not just ones occurring in the chosen bases.
# A bit 0 allows strong colors 2,3; a bit 1 allows 4,5.
local = {}
for k in (3,5):
    E = expand((k,))
    ix = {e:i for i,e in enumerate(E)}
    pend = [edge(connector(j),9*k+j) for j in range(k)]
    pendset = set(pend)
    satbits, failed = [], []
    with Glucose4(bootstrap_with=encode(E)) as S:
        for bits in product(range(2),repeat=k):
            units = [var(ix[e],0) for e in pend]
            for j,b in enumerate(bits):
                for i,e in enumerate(E):
                    if connector(j) in e and e != pend[j]:
                        units.extend(-var(i,c) for c in ((2,3) if b else (4,5)))
            if not S.solve(assumptions=units):
                failed.append(bits)
                continue
            C = model(S,E)
            assert all(C[ix[e]] == 0 for e in pend)
            for j,b in enumerate(bits):
                assert all(c in (0,1,2+2*b,3+2*b)
                           for e,c in zip(E,C) if connector(j) in e)
            local[k,bits] = [(e,c) for e,c in zip(E,C) if e not in pendset]
            satbits.append(bits)
            orbit = [tuple(bits[(a+s*i)%k]^t for i in range(k))
                     for a,s,t in product(range(k),(-1,1),(0,1))]
            if bits == min(orbit):
                print("palette witness k",k,"bits",digits(bits),
                      "lex incl pendants",digits(C),flush=True)
    print("palette k",k,"SAT",len(satbits),"of",2**k,"failed",failed,flush=True)

# Glue and independently verify on every labeled matching, even those skipped
# by symmetry in the unrestricted SAT run.
for lengths,orbits in families:
    checked = missing = 0
    for ms in orbits.values():
        for M in ms:
            bits = [0]*sum(lengths)
            colors = {}
            for a,b in M:
                bits[b] = 1
                colors[edge(connector(a),connector(b))] = 0
            start = 0
            for k in lengths:
                key = (k,tuple(bits[start:start+k]))
                if key not in local:
                    missing += 1
                    break
                for (u,v),c in local[key]:
                    colors[9*start+u,9*start+v] = c
                start += k
            else:
                E = expand(lengths,M)
                assert colors.keys() == set(E)
                verify(E,[colors[e] for e in E])
                checked += 1
    print("glued labeled graphs",lengths,"verified",checked,
          "missing local prescription",missing,flush=True)
```
