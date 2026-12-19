```python
from itertools import combinations
from collections import Counter
from pysat.solvers import Minisat22

# Same host, now with independent lobe patterns and all central arcs optional.
n = 15
V = range(n)
allv = (1 << n) - 1
faces = [(t, 3+(t+1)%3, 3+(t+2)%3) for t in range(3)]
edges = {(u,v) for u,v in combinations(range(6), 2) if u%3 != v%3}
for t,F in enumerate(faces):
    block = F + tuple(range(6+3*t, 9+3*t))
    edges.update(tuple(sorted((block[i],block[j])))
                 for i,j in combinations(range(6),2) if i%3 != j%3)
arcs = sorted(edges | {(v,u) for u,v in edges})
assert len(arcs) == 78
m = len(arcs)
def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

neigh = [0]*n
out = [0]*n
inc = [0]*n
for j,(u,v) in enumerate(arcs):
    neigh[u] |= 1 << v
    out[u] |= 1 << j
    inc[v] |= 1 << j

# Enumerate all oriented A,S,B with |S|=2 that can be empty cuts or
# sole-crossing witnesses for a HEAVY arc. Even after removing that arc,
# every vertex needs >=3 host neighbors on its own side or in S.
bad = [sum(1 << v for v in V if (neigh[v] & ~T).bit_count() < 3)
       for T in range(1 << n)]
ou = [0]*(1 << n)
iu = ou.copy()
for T in range(1,1 << n):
    bit = T & -T
    v = bit.bit_length()-1
    ou[T] = ou[T ^ bit] | out[v]
    iu[T] = iu[T ^ bit] | inc[v]
cuts = set()
admissible = 0
for a,b in combinations(V,2):
    rest = allv ^ (1 << a) ^ (1 << b)
    A = (rest-1) & rest
    while A:
        B = rest ^ A
        if not (A & bad[B] or B & bad[A]):
            admissible += 1
            cuts.add(ou[A] & iu[B])
        A = (A-1) & rest
assert 0 not in cuts
minimal = []
for Q in sorted(cuts,key=lambda q:(q.bit_count(),q)):
    if not any((P & Q) == P for P in minimal):
        minimal.append(Q)
print("admissible ordered partitions / distinct arc masks / inclusion-minimal masks:",
      admissible, len(cuts), len(minimal), flush=True)
print("minimal crossing mask sizes:", sorted(Counter(q.bit_count() for q in minimal).items()))

# Every retained cut must be hit. Conversely, an empty cut in a
# degree-feasible digraph is admissible, so hitting these implies strong
# 3-connectivity. If e alone hits any admissible cut, it alone hits a
# retained subcut, since the digraph hits every retained subcut.
cnf = []
nv = m
def fresh():
    global nv
    nv += 1
    return nv
def semidegree(mask):
    E = [i+1 for i in bits(mask)]
    d = len(E)
    high = fresh()
    cnf.extend(list(c) for c in combinations(E,d-2))  # degree >=3
    cnf.extend([-high,*c] for c in combinations(E,d-3))
    cnf.extend([high,*(-i for i in c)] for c in combinations(E,4))
    return high
O = [semidegree(x) for x in out]
I = [semidegree(x) for x in inc]
cnf.extend([O[v],I[v]] for v in V)
cert = [[] for _ in arcs]
for Q in minimal:
    E = [i+1 for i in bits(Q)]
    cnf.append(E)
    for e in E:
        w = fresh()
        cert[e-1].append(w)
        cnf.extend([-w,-f] for f in E if f != e)
groups = [fresh() for _ in range(4)]
for j,(u,v) in enumerate(arcs):
    t = (max(u,v)-6)//3 if max(u,v) >= 6 else 3
    cnf.append([-groups[t],-(j+1),-O[u],-I[v],*cert[j]])
print("SAT variables / clauses:", nv,len(cnf), flush=True)
model = None
with Minisat22(bootstrap_with=cnf) as solver:
    for G in [(),(0,),(0,1),(0,1,2),(3,),(0,3),(0,1,3),(0,1,2,3)]:
        sat = solver.solve(assumptions=[groups[g] if g in G else -groups[g] for g in range(4)])
        print("criticality required in", G, "(3=core):", "SAT" if sat else "UNSAT", flush=True)
        if sat and len(G)==4:
            model = set(solver.get_model())

if model is not None:
    D = [e for j,e in enumerate(arcs,1) if j in model]
    adj = [sum(1 << v for u,v in D if u == i) for i in V]
    def reach(u, S, skip=None):
        reached = frontier = 1 << u
        while frontier:
            nxt = 0
            for v in bits(frontier):
                row = adj[v]
                if skip and v == skip[0]:
                    row &= ~(1 << skip[1])
                nxt |= row
            frontier = nxt & ~reached & ~S
            reached |= frontier
        return reached
    sets = [sum(1 << v for v in T) for d in range(3) for T in combinations(V,d)]
    deg = [(sum(y == v for x,y in D),adj[v].bit_count()) for v in V]
    assert all(min(p)>=3 and max(p)>3 for p in deg)
    assert all(reach(u,S)==(allv ^ S) for S in sets for u in bits(allv ^ S))
    gatepairs = {sum(1<<v for v in p) for F in faces for p in combinations(F,2)}
    witnesses = []
    gateheavy = 0
    for u,v in D:
        ws = [S for S in sets if not S & ((1<<u)|(1<<v))
              and not reach(u,S,(u,v)) & (1<<v)]
        assert ws
        gateheavy += int(deg[u][1]>3 and deg[v][0]>3 and bool(gatepairs.intersection(ws)))
        witnesses.append((u,v,tuple(bits(ws[0]))))
    print("arcs:",D)
    print("degree pairs (in,out):",deg)
    print("verified deletion sets:",len(sets),"gateway-pair-certified heavy arcs:",gateheavy)
    print("arc witnesses:",witnesses)
```
