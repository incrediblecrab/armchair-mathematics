```python
from collections import Counter
from itertools import combinations, permutations, product
from math import comb
from pysat.solvers import Minisat22

# A finite certificate for arbitrary nested Heawood star products, not just
# a bounded number of joins. Test every set of simultaneous substitutions,
# including adjacent substituted vertices and all three root ports.
lines = ((0,1,2), (0,3,4), (0,5,6), (1,3,5),
         (1,4,6), (2,3,6), (2,4,5))
root = 7
ports = lines[0]
V = tuple(u for u in range(14) if u != root)
N = {p:tuple(7+i for i,L in enumerate(lines) if p in L) for p in range(7)}
N.update({7+i:L for i,L in enumerate(lines)})
ends = [(u,v) for u in range(14) for v in N[u]]
slot = {uv:i for i,uv in enumerate(ends)}
K = (0,1,2)
perms = list(permutations(K))

# Check the port symmetries actually used to reduce the outer boundary.
line_sets = {frozenset(L) for L in lines}
port_actions = {tuple(p[i] for i in ports) for p in permutations(range(7))
                if set(p[:3]) == set(ports)
                and {frozenset(p[i] for i in L) for L in lines} == line_sets}
assert port_actions == set(perms)

def R(E,P):
    return (all(e != p for e,p in zip(E,P)) and len(set(P)) >= 2
            and not len(set(E)) == len(set(P)) == 3)

def canonical(E,P):
    return min((tuple(f[E[i]] for i in order), tuple(f[P[i]] for i in order))
               for f in perms for order in perms)

triples = list(product(K, repeat=3))
orbits = Counter(canonical(E,P) for E in triples for P in triples if R(E,P))
assert len(orbits) == 7 and sum(orbits.values()) == 180

def lit(s,k):
    return 3*s+k+1

modes = {u:3*len(ends)+j+1 for j,u in enumerate(V)}
own = {u:[slot[u,v] for v in N[u]] for u in V}
opp = {u:[slot[v,u] for v in N[u]] for u in V}
clauses = []
for s in range(len(ends)):
    clauses.append([lit(s,k) for k in K])
    clauses.extend([-lit(s,j),-lit(s,k)] for j,k in combinations(K,2))
for (u,v),s in slot.items():
    if u < v:
        clauses.extend([-lit(s,k),-lit(slot[v,u],k)] for k in K)
for u in V:
    P,E,m = own[u],opp[u],modes[u]
    for k in K:
        # Ordinary vertex: own ends constant; observations nonconstant.
        # Edge properness then limits its observations to the other two.
        clauses.extend([m,-lit(P[0],k),lit(p,k)] for p in P[1:])
        clauses.append([m]+[-lit(e,k) for e in E])
        # Substitution site: own ends nonconstant.
        clauses.append([-m]+[-lit(p,k) for p in P])
    # Exclude simultaneous rainbow triples; impossible at ordinary vertices
    # already. Opposite ends have been constrained to differ separately.
    for p in perms:
        for e in perms:
            if all(a != b for a,b in zip(p,e)):
                clauses.append([-lit(s,k) for s,k in zip(P+E,p+e)])

# Decode and independently check every witness against the local definitions.
# T realizes an ordinary coloured vertex; R is the interface required from
# its replacement. On an edge between replacements the slots are shared.
outerE = [slot[root,t] for t in ports]
outerP = [slot[t,root] for t in ports]
def short(t):
    return ''.join(map(str,t))

total = 0
with Minisat22(bootstrap_with=clauses) as solver:
    for (E,P),size in sorted(orbits.items()):
        bc = [lit(s,k) for s,k in zip(outerE+outerP,E+P)]
        hits = Counter()
        for mask in range(1 << len(V)):
            choices = [modes[u] if mask >> j & 1 else -modes[u] for j,u in enumerate(V)]
            assert solver.solve(assumptions=bc+choices), (E,P,mask)
            model = solver.get_model()
            value = [next(k for k in K if model[lit(s,k)-1] > 0) for s in range(len(ends))]
            assert tuple(value[s] for s in outerE+outerP) == E+P
            for j,u in enumerate(V):
                p = tuple(value[s] for s in own[u])
                e = tuple(value[s] for s in opp[u])
                assert all(a != b for a,b in zip(p,e))
                if mask >> j & 1:
                    assert R(e,p)
                else:
                    assert len(set(p)) == 1 and len(set(e)) == 2
            hits[mask.bit_count()] += 1
        assert hits == {j:comb(13,j) for j in range(14)}
        print("E,P:",short(E),short(P),"orbit:",size,"verified substitution masks:",sum(hits.values()))
        total += sum(hits.values())
print("Checked witnesses:",total,"labelled boundary/mask pairs covered:",sum(orbits.values())*2**13)
print("Closing state E=000,P=112 with root colour 0 is covered:",
      canonical((0,0,0),(1,1,2)) in orbits)
```
