```python
from itertools import combinations, pairwise
from time import monotonic
from shutil import which
import networkx as nx
from pysat.solvers import Cadical195

G = nx.from_graph6_bytes(br'Y?\rfto{F|^s~c~g^}n~g~~r~tF~}F~~J~}s~~{F~~wP~~}b~~{~~~_?')
assert len(G) == 26
joins = [(p,o) for p in (0,1) for o in (0,12)]

# Direct six-subset encoding for the independently generated control.
for p,o in joins:
    labels = list(range(p,26,2)) + list(range(o,o+14))
    M = [[0]*27 for _ in range(27)]
    for i,j in combinations(range(27),2):
        M[i][j] = M[j][i] = (1+14*i+j-13 if i<13<=j
                              else -int(G.has_edge(labels[i],labels[j])))
    distinct, units, conflicts = set(), {}, {}
    surviving = [0,0,0]
    total = 0
    for q in combinations(range(27),6):
        i,j,k,l,m,n = q
        total += 1
        for t,edges in enumerate((
            (M[i][n],M[n][j],M[j][m],M[m][k],M[k][l]),
            (M[n][i],M[i][m],M[m][j],M[j][l],M[l][k]),
            (M[i][j],M[j][k],M[k][l],M[l][m],M[m][n],M[i][n]))):
            if (-1 if t<2 else 0) in edges:
                continue
            surviving[t] += 1
            clause = tuple(sorted(x if t<2 else -x for x in edges if x>0))
            assert clause
            distinct.add(clause)
            if t==2:
                assert len(clause)==2
                conflicts.setdefault(tuple(-x for x in clause), q)
            elif len(clause)==1:
                units.setdefault(clause[0], (("F","R")[t],q))
    assert total == 296010
    with Cadical195(bootstrap_with=sorted(distinct,key=lambda c:(len(c),c))) as s:
        ans = s.solve()
    print("control",p,o,"subsets",total,"surviving F,R,C",surviving,
          "distinct red/blue",sum(c[0]>0 for c in distinct),len(conflicts),
          "SAT?",ans,flush=True)
    for (a,b),cycle in conflicts.items():
        if a in units and b in units:
            edge = lambda x: ((x-1)//14,13+(x-1)%14)
            print("three-clause refutation: forced blue",edge(a),units[a],
                  "and",edge(b),units[b],"forbidden together by C",cycle,flush=True)
            break
    del distinct, units, conflicts

# Is there a short, seed-independent reason for the four UNSAT results?
# A reflected red P5 in the right core forces its largest vertex blue to
# EVERY left vertex. A blue increasing P5 in the left then closes a blue C6.
# The other obstruction exchanges left/right and uses a forward red P5.
E = [[0]*26 for _ in range(26)]
nv = 0
def new():
    global nv
    nv += 1
    return nv
for i,j in combinations(range(26),2):
    E[i][j] = E[j][i] = new()
cnf = []
R = {(i,j):-E[i][j] for i in range(26) for j in range(26) if i!=j}
for t in range(2,6):
    nxt = {}
    for i,j in combinations(range(26),2):
        if j-i<t:
            continue
        for u,v in ((i,j),(j,i)):
            tail = []
            if t<5:
                nxt[u,v] = new()
                tail = [nxt[u,v]]
            for w in range(i+1,j):
                if (v,w) in R:
                    cnf.append([E[u][v],-R[v,w]]+tail)
    R = nxt
B = {(i,j):E[i][j] for i,j in combinations(range(26),2)}
paths = {}
for t in (2,3):
    nxt = {}
    for i,j in combinations(range(26),2):
        if j-i>=t:
            z = nxt[i,j] = new()
            for k in range(i+t-1,j):
                cnf.append([-B[i,k],-E[k][j],z])
    B = paths[t] = nxt
for i,j in combinations(range(26),2):
    for k in range(i+2,j-2):
        cnf.append([-E[i][j],-paths[2][i,k],-paths[3][k,j]])

for p,o in joins:
    extra = []
    flags = []
    for side,order,blue in (
        (range(p,26,2),(0,1,2,3,4),True),
        (range(o,o+14),(4,0,3,1,2),False),
        (range(p,26,2),(0,4,1,3,2),False),
        (range(o,o+14),(0,1,2,3,4),True)):
        z = new()
        flags.append(z)
        for q in combinations(side,5):
            extra.append([(-1 if blue else 1)*E[q[i]][q[j]]
                          for i,j in pairwise(order)] + [z])
    a,b,c,d = flags
    extra.extend(([-a,-b],[-c,-d]))
    with Cadical195(bootstrap_with=cnf+extra) as s:
        end = monotonic()+48
        ans = None
        while ans is None and monotonic()<end:
            s.conf_budget(3000)
            ans = s.solve_limited()
        print("all seeds: can evade both five-vertex obstructions?",p,o,ans,
              "conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans is True:
            pos = {v for v in s.get_model() if v>0}
            H = nx.Graph()
            H.add_nodes_from(range(26))
            H.add_edges_from((i,j) for i,j in combinations(range(26),2) if E[i][j] in pos)
            print("obstruction-evading seed (NOT a join model):",
                  repr(nx.to_graph6_bytes(H,header=False).strip().decode()),flush=True)
print("available external checkers:",{x:which(x) for x in ("drat-trim","lrat-check","gratgen","g++")})
```
