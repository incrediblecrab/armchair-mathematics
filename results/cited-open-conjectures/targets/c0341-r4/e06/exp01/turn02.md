```python
from collections import Counter
from itertools import combinations
from functools import reduce
from operator import or_
import networkx as nx
from pysat.solvers import Solver

H = nx.cycle_graph(4)
for s in (0, 1):
    u,v,w,a,b,c = range(len(H), len(H)+6)
    H.add_nodes_from((u,v,w,a,b,c))
    y = s+2
    H.add_edges_from(((y,u),(y,v),(u,a),(v,a),(w,b),(w,c),(a,b),(a,c)))
    for i,j,L in ((u,v,11),(b,c,11),(s,w,7)):
        nx.add_path(H,[i,*range(len(H),len(H)+L-1),j])

planar, emb = nx.check_planarity(H)
assert planar
seen, F = set(), []
for u in emb:
    for v in emb[u]:
        if (u,v) not in seen:
            f = tuple(emb.traverse_face(u,v,seen))
            F.append(min(p[i:]+p[:i] for p in (f,f[::-1]) for i in range(len(f))))
F.sort()
assert len(F)==12 and all(len(set(f))==len(f)==13 for f in F)

# Exact C11 homomorphisms on the base, including all possible gluing rims.
def var(u,h):
    return 1+11*u+h
models = {}
with Solver(name="g3") as sol:
    for u in H:
        row = [var(u,h) for h in range(11)]
        sol.add_clause(row)
        for i,j in combinations(row,2):
            sol.add_clause([-i,-j])
    for u,v in H.edges:
        for h in range(11):
            sol.add_clause([-var(u,h),var(v,(h-1)%11),var(v,(h+1)%11)])
    for i,f in enumerate(F):
        for exc in range(13):
            lab = [0]
            for j in range(13):
                lab.append((lab[-1]+(1 if j!=exc else -1))%11)
            assert lab.pop()==0
            assert sol.solve(assumptions=[var(v,h) for v,h in zip(f,lab)])
            positive = set(t for t in sol.get_model() if t>0)
            m = tuple(next(h for h in range(11) if var(u,h) in positive) for u in range(len(H)))
            assert tuple(m[v] for v in f)==tuple(lab)
            assert all((m[u]-m[v])%11 in (1,10) for u,v in H.edges)
            models[i,exc] = m

f = F[0]
rename = {v:f[(h+6)%13] for h,v in enumerate(f)}
rename.update({u:68+h for h,u in enumerate(sorted(set(H)-set(f)))})
D = nx.compose(H,nx.relabel_nodes(H,rename))
lab = dict(enumerate(models[0,0]))
offset = lab[f[6]]
for u,v in rename.items():
    h = (models[0,7][u]+offset)%11
    assert v not in lab or h==lab[v]
    lab[v]=h
assert len(lab)==len(D)==123
S = {v:sum(1<<((h+2*j)%11) for j in range(5)) for v,h in lab.items()}
assert all(s.bit_count()==5 for s in S.values()) and all(not S[u]&S[v] for u,v in D.edges)
print("checked rooted base C11 maps:",len(models))
print("chosen base seam:",f,"second index h goes to (h+6)%13")
print("chosen double C11 map in vertex order 0..122 (A=10):",
      ''.join('0123456789A'[lab[i]] for i in range(123)),flush=True)

# Compute actual length-L walk reachability in the disjoint-five-set graph,
# independently of any endpoint-overlap formula.
pal = [m for m in range(1<<11) if m.bit_count()==5]
ix = {m:i for i,m in enumerate(pal)}
adj = [[j for j,y in enumerate(pal) if not x&y] for x in pal]
assert len(pal)==462 and all(len(n)==6 for n in adj)
reach = [[1<<i for i in range(len(pal))]]
for L in range(1,12):
    prev = reach[-1]
    reach.append([reduce(or_,(prev[j] for j in row)) for row in adj])

M = [m for m in range(1<<13) if not m & ((m<<1)|(m>>12))]
def holes(m):
    return tuple(i for i in range(13) if not ((m>>i | m>>((i+1)%13))&1))
six = {holes(m)[0]:m for m in M if m.bit_count()==6}
weak = [m for m in M if m.bit_count()==5]
assert max(m.bit_count() for m in M)==6 and len(six)==13 and len(weak)==91
placements = []
for a,b,c in combinations(range(13),3):
    arms=(c-b,13-c+a,b-a)
    if sum(L%2 for L in arms)==1:
        placements.append(((a,b,c),arms))
hist = Counter()
tight = None
for m in weak:
    cls = [m]+[six[h] for h in range(13) if h not in holes(m)]
    assert len(cls)==11
    sets = [sum(((z>>i)&1)<<col for col,z in enumerate(cls)) for i in range(13)]
    assert all(x in ix for x in sets) and all(not sets[i]&sets[(i+1)%13] for i in range(13))
    for (a,b,c),(A,B,C) in placements:
        hubs = reach[A][ix[sets[a]]] & reach[B][ix[sets[b]]] & reach[C][ix[sets[c]]]
        n = hubs.bit_count()
        hist[n]+=1
        if tight is None or n<tight[0]:
            tight=(n,m,(a,b,c),(A,B,C),[pal[j] for j in range(len(pal)) if hubs>>j&1])
print("boundary orbits, placements, total, failures:",len(weak),len(placements),sum(hist.values()),hist[0])
print("exact hub counts:",sorted(hist.items()))
print("minimum case (count,weak mask,anchors,arms,hub five-set masks):",tight)
```
