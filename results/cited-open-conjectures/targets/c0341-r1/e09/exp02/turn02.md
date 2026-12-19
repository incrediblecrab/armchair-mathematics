```python
import itertools as it
import time
import numpy as np
import networkx as nx
from pysat.solvers import Solver

# All icosahedral marked edges are equivalent when assignments are unrestricted.
G = nx.icosahedral_graph()
u,v = min(tuple(sorted(e)) for e in G.edges)
c,d = sorted(set(G[u]) & set(G[v]))
R = (u,c,v,d)
fixed = set(R)
def edge(a,b):
    return tuple(sorted((a,b)))
rim = {edge(R[i],R[(i+1)%4]) for i in range(4)}
H = G.copy()
H.remove_edge(u,v)
E = sorted({edge(a,b) for a,b in H.edges} - rim)
J = {e:i for i,e in enumerate(E)}
inside = sorted(set(G)-fixed)
near = [j for j,e in enumerate(E) if fixed.intersection(e)]
far = [j for j in range(len(E)) if j not in near]
assert len(E)==25 and len(near)==10
colors = [sum(1<<j for j in s) for s in it.combinations(range(5),2)]
states = [(3,12,3,12),(3,12,17,12),(3,12,3,20)]

# Eligibility CNF over exactly-one path types 1=(1,6),2=(2,5),3=(3,4).
def t(j,k):
    return 3*j+1+k   # 1 is reserved for constant true
basecnf = [[1]]
for j in range(len(E)):
    a,b,c = (t(j,k) for k in (1,2,3))
    basecnf += [[a,b,c],[-a,-b],[-a,-c],[-b,-c]]
cycles = []
def walk(p):
    z,w = p[0],p[-1]
    if len(p)>=3 and H.has_edge(w,z) and p[1]<w:
        es = [edge(a,b) for a,b in zip(p,p[1:]+[z])]
        q = tuple(J[e] for e in es if e in J)
        cycles.append((len(es)-len(q),q))
    if len(p)<5:
        for x in H[w]:
            if x>z and x not in p:
                walk(p+[x])
for z in H:
    walk([z])
for r,q in cycles:
    for ks in it.product((1,2,3),repeat=len(q)):
        if r+sum(ks) in (3,5):
            basecnf.append([-t(j,k) for j,k in zip(q,ks)])

# Count exhaustive rim-incident perturbations for all six antipodal pole pairs.
centers = []
for p in G:
    z = next(x for x,h in nx.single_source_shortest_path_length(G,p).items() if h==3)
    if p<z:
        centers.append((p,z))
nearrows = np.array(list(it.product((1,2,3),repeat=len(near))),dtype=np.uint8)
boxes = {}
for p,z in centers:
    rings = {edge(a,b) for h in (p,z) for a,b in G.subgraph(list(G[h])).edges}
    farvals = tuple(2 if E[j] in rings else 1 for j in far)
    if farvals not in boxes:
        arr = np.zeros((len(nearrows),25),dtype=np.uint8)
        arr[:,near] = nearrows
        arr[:,far] = farvals
        valid = np.ones(len(arr),dtype=bool)
        for r,q in cycles:
            total = r+arr[:,list(q)].sum(axis=1)
            valid &= (total!=3)&(total!=5)
        boxes[farvals] = int(valid.sum())
    print('pole pair',p,z,'eligible rim perturbations',boxes[farvals],flush=True)
print('distinct eligible rim-incident disks',sum(boxes.values()),'marked edge',u,v,'rim',R,flush=True)

# Minimize largest elimination bag, then total table work.
D = {x:set(H[x]) & set(inside) for x in inside}
def cost(order):
    A = {x:set(a) for x,a in D.items()}
    w = []
    for x in order:
        ns = A.pop(x)
        w.append(len(ns))
        for y in ns:
            A[y].discard(x)
            A[y].update(ns-{y})
    return (max(w),sum(10**i for i in w))
order = min(it.permutations(inside),key=cost)
print('elimination order',order,'cost',cost(order),flush=True)

def build(rs):
    # Table entries are SAT literals. Only forward implications are needed:
    # whenever an extending coloring exists the final entry must be true.
    # Conversely choosing all entries to be their exact DP values is a model.
    cnf = list(basecnf)
    top = 1+3*len(E)
    boxids = []
    for vals in boxes:
        top += 1
        boxids.append(top)
        cnf.extend([[-top,t(j,k)] for j,k in zip(far,vals)])
    top += 1
    near_mode = top
    cnf.append([-near_mode]+boxids)
    f = dict(zip(R,rs))
    factors = []
    for j,(a,b) in enumerate(E):
        sc = tuple(x for x in (a,b) if x not in fixed)
        tab = {}
        for vs in it.product(colors,repeat=len(sc)):
            h = dict(zip(sc,vs))
            overlap = (h.get(a,f.get(a)) & h.get(b,f.get(b))).bit_count()
            tab[vs] = (-t(j,2),-t(j,1),t(j,2))[overlap]
        factors.append((sc,tab))
    memo = {}
    for x in order:
        hit = [(sc,tab) for sc,tab in factors if x in sc]
        factors = [(sc,tab) for sc,tab in factors if x not in sc]
        ns = tuple(sorted(set().union(*(set(sc) for sc,tab in hit))-{x}))
        allvars = ns+(x,)
        look = [(tuple(allvars.index(y) for y in sc),tab) for sc,tab in hit]
        out = {}
        for a in it.product(colors,repeat=len(ns)):
            terms = set()
            for b in colors:
                h = a+(b,)
                lits = {tab[tuple(h[i] for i in ids)] for ids,tab in look}
                lits.discard(1)
                if -1 not in lits and not any(-l in lits for l in lits):
                    terms.add(tuple(sorted(lits)))
            key = tuple(sorted(terms))
            if not key:
                val = -1
            elif () in terms:
                val = 1
            elif len(key)==len(key[0])==1:
                val = key[0][0]
            elif key in memo:
                val = memo[key]
            else:
                top += 1
                val = memo[key] = top
                cnf.extend([[-l for l in term]+[val] for term in key])
            out[a] = val
        factors.append((ns,out))
    assert len(factors)==1 and factors[0][0]==()
    cnf.append([-factors[0][1][()]])
    return cnf,near_mode

def verify_missing(ks,rs):
    # Independent ordinary coloring SAT check on any reported obstruction.
    f = dict(zip(R,rs))
    C = []
    def X(x,i): return 1+10*x+i
    for x in H:
        C.append([X(x,i) for i in range(10)])
        if x in f:
            C.append([X(x,colors.index(f[x]))])
    for (a,b),k in zip(E,ks):
        for i,s in enumerate(colors):
            for h,z in enumerate(colors):
                if (s&z).bit_count() not in ({0},{1,2},{0,1})[k-1]:
                    C.append([-X(a,i),-X(b,h)])
    with Solver(name='g3',bootstrap_with=C) as S:
        assert not S.solve()
    assert all(r+sum(ks[j] for j in q) not in (3,5) for r,q in cycles)

for rs in states:
    cnf,near_mode = build(rs)
    print('rim masks',rs,'inverse-CSP clauses',len(cnf),flush=True)
    with Solver(name='g4',bootstrap_with=cnf) as S:
        for label,ass,budget in [('all rim perturbations',[near_mode],30000),
                                 ('unrestricted',[-near_mode],45000)]:
            start = time.monotonic()
            S.conf_budget(budget)
            ans = S.solve_limited(assumptions=ass)
            print(label,'eligible disk MISSING this state?',ans,
                  'conflicts cumulative',S.accum_stats()['conflicts'],
                  'sec',round(time.monotonic()-start,2),flush=True)
            if ans:
                model = set(S.get_model())
                ks = [next(k for k in (1,2,3) if t(j,k) in model) for j in range(len(E))]
                verify_missing(ks,rs)
                print('verified missing state:',R,list(zip(E,ks)),flush=True)
```
