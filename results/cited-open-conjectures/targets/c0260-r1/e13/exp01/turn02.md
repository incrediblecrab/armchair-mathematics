```python
from itertools import combinations, permutations, product
from collections import Counter
from pathlib import Path
import networkx as nx
from pysat.solvers import Minisat22

def edge(u, v):
    return min(u, v), max(u, v)

def formula(G):
    E = sorted(edge(*e) for e in G.edges)
    ix = {e:i for i,e in enumerate(E)}
    var = lambda i,c: 1 + 6*i + c
    cnf, conflicts = [], []
    for i in range(len(E)):
        row = [var(i,c) for c in range(6)]
        cnf += [row] + [[-a,-b] for a,b in combinations(row,2)]
    for i,j in combinations(range(len(E)),2):
        e,f = E[i],E[j]
        if set(e) & set(f):
            lo = 0
        elif any(G.has_edge(u,v) for u in e for v in f):
            lo = 2
        else:
            continue
        conflicts.append((i,j,lo))
        cnf += [[-var(i,c),-var(j,c)] for c in range(lo,6)]
    return E,ix,var,cnf,conflicts

def profiles():
    single = []
    for c in range(6):
        masks = {sum(1<<s for s in t if s>=2)
                 for t in combinations(set(range(6))-{c},2)}
        single.extend((c,a,b) for a,b in product(masks,repeat=2) if not a&b)
    single.sort()
    actions = []
    for a,b in product(permutations(range(2)),permutations(range(2,6))):
        g = a+b
        def tr(m):
            return sum(1<<g[i] for i in range(2,6) if m&(1<<i))
        actions.append({p:(g[p[0]],tr(p[1]),tr(p[2])) for p in single})
    pending = set(product(single,repeat=2))
    ans = []
    for p,q in sorted(pending):
        if (p,q) in pending:
            orb = {(t[p],t[q]) for t in actions}
            pending -= orb
            ans.append((p,q,len(orb)))
    assert not pending and sum(x[2] for x in ans)==len(single)**2
    return single,ans

P = nx.petersen_graph()
H = P.copy()
H.remove_nodes_from([0,1])
roots, leaves = [4,5,2,6], [10,11,12,13]
H.add_edges_from(zip(roots,leaves))
E,ix,var,cnf,conflicts = formula(H)
single,reps = profiles()
print("full profiles per host edge, ordered two-edge representatives:",len(single),len(reps))
failed = []
with Minisat22(bootstrap_with=cnf) as s:
    def solve(order, colors, masks):
        A = []
        for i,k in enumerate(order):
            r,l = roots[k],leaves[k]
            A.append(var(ix[edge(r,l)],colors[i]))
            A += [-var(ix[edge(r,v)],c) for v in H[r] if v!=l
                  for c in range(2,6) if masks[i]&(1<<c)]
        if not s.solve(assumptions=A):
            return None
        m = {x for x in s.get_model() if x>0}
        assert all((abs(x) in m)==(x>0) for x in A)
        W = [next(c for c in range(6) if var(i,c) in m) for i in range(len(E))]
        assert all(W[i]!=W[j] or W[i]<lo for i,j,lo in conflicts)
        return ''.join(map(str,W))

    for order in [(0,1,2,3),(0,2,1,3),(0,3,1,2)]:
        cnt = Counter()
        for p,q,n in reps:
            colors = (p[0],p[0],q[0],q[0])
            masks = p[1:]+q[1:]
            if solve(order,colors,masks) is not None:
                cnt["original SAT reps"] += 1
                continue
            cnt["original UNSAT reps"] += 1
            cnt["original UNSAT labeled"] += n
            # At a root with two surviving induced colors, both ordinary
            # colors are free. Only switch ordinary stubs to ordinary colors.
            # Distinct join edges are independent, even when roots are adjacent.
            options = [(0,1) if c<2 and m.bit_count()==2 else (c,)
                       for c,m in zip(colors,masks)]
            repairs = []
            for t in product(*options):
                w = solve(order,t,masks)
                if w is not None:
                    repairs.append((sum(x!=y for x,y in zip(t,colors)),t,w))
            if repairs:
                cnt["repaired reps"] += 1
                best = min(repairs)
            else:
                best = None
            failed.append((order,p,q,n,best,len(repairs)))
        print("P roots in order",[roots[i] for i in order],dict(cnt),flush=True)
print("frozen failures and minimum-change repairs (order indices, profiles, orbit size, repair, #working stub tuples):")
for row in failed:
    print(row)
print("P fragment lex edges",E)
print("local graph dataset candidates:",
      sorted(str(p) for p in Path('.').rglob('*')
             if p.is_file() and (p.suffix.lower() in {'.g6','.s6','.gdb','.scd'}
                                 or 'snark' in p.name.lower() or 'oddness' in p.name.lower()))[:100])
```
