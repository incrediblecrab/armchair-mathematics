```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from functools import lru_cache
from pysat.solvers import Solver
from pysat.card import CardEnc
import gzip, os, pickle, tempfile

perms = list(permutations(range(3)))
graphs, generators = {}, {}

def make_graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert u != v and v not in adj[u]
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(a) == 3 for a in adj)
    return tuple(tuple(sorted(a)) for a in adj)

pairs = list(combinations(range(5), 2))
graphs["P"] = make_graph(10, [(i, j) for i, j in combinations(range(10), 2)
                               if set(pairs[i]).isdisjoint(pairs[j])])
generators["P"] = []
for k in range(4):
    p = list(range(5))
    p[k], p[k+1] = p[k+1], p[k]
    generators["P"].append(tuple(pairs.index(tuple(sorted((p[i], p[j]))))
                                 for i, j in pairs))

edges = []
gens = []
for b in range(3):
    a = 1 + 7*b
    edges += [(a+i, a+j) for i in range(3) for j in range(3, 6)
              if (i, j) != (0, 3)]
    edges += [(a, a+6), (a+3, a+6), (0, a+6)]
    for swaps in [[(1, 2)], [(4, 5)], [(0, 3), (1, 4), (2, 5)]]:
        p = list(range(22))
        for i, j in swaps:
            p[a+i], p[a+j] = p[a+j], p[a+i]
        gens.append(tuple(p))
for b in (0, 1):
    p = list(range(22))
    for j in range(7):
        a = 1 + 7*b + j
        p[a], p[a+7] = p[a+7], p[a]
    gens.append(tuple(p))
graphs["A"] = make_graph(22, edges)
generators["A"] = gens

def reps(name, arity):
    g = graphs[name]
    todo = ({(i,) for i in range(len(g))} if arity == 1 else
            {(i,j) for i in range(len(g)) for j in range(len(g))
             if i != j and j not in g[i]})
    for p in generators[name]:
        assert all({p[j] for j in g[i]} == set(g[p[i]]) for i in range(len(g)))
    out = []
    while todo:
        root = min(todo)
        stack = [root]
        todo.remove(root)
        while stack:
            t = stack.pop()
            for p in generators[name]:
                u = tuple(p[i] for i in t)
                if u in todo:
                    todo.remove(u)
                    stack.append(u)
        out.append(root)
    return out

def clauses(adj):
    for i, ns in enumerate(adj, 1):
        for j, k in combinations(ns, 2):
            yield [i, j+1, k+1]
            yield [-i, -j-1, -k-1]

def local(name, removed):
    g = graphs[name]
    keep = [i for i in range(len(g)) if i not in removed]
    ix = {v:i for i,v in enumerate(keep)}
    adj = [[ix[j] for j in g[v] if j in ix] for v in keep]
    ports = [tuple(ix[j] for j in g[v]) for v in removed]
    rows = set()
    with Solver(name="g3", bootstrap_with=list(clauses(adj))) as s:
        for i in range(1,len(keep)+1):
            s.add_clause([i,-i])
        for model in s.enum_models():
            black = {i-1 for i in model if i > 0}
            load = [sum((i in black) == (j in black) for j in ns)
                    for i,ns in enumerate(adj)]
            assert max(load) <= 1
            states = [sum(((i in black) + 2*load[i]) << (2*h)
                          for h,i in enumerate(port)) for port in ports]
            rows.add((2*len(black)-len(keep), *states))
    assert rows and all((-d, *(q ^ 21 for q in qs)) in rows for d,*qs in rows)
    return rows

def reorder(q,p):
    return sum(((q >> (2*j)) & 3) << (2*i) for i,j in enumerate(p))

compatible = [[] for _ in range(64)]
for left in range(64):
    for old in range(64):
        eq = 0
        for i in range(3):
            a, b = (old >> (2*i)) & 3, (left >> (2*i)) & 3
            if (a ^ b) & 1:
                continue
            if (a | b) & 2:
                break
            eq |= 1 << i
        else:
            compatible[left].append((old, eq))

def freeze(m):
    return tuple(sorted(m.items()))

relations, relation_ids = [], {}
def intern(r):
    r = tuple(r)
    if r not in relation_ids:
        relation_ids[r] = len(relations)
        relations.append(r)
    return relation_ids[r]

seeds, ends, cells = {}, {}, {}
for name,g in graphs.items():
    cr, pr = reps(name,1), reps(name,2)
    print(name, "cap orbits", len(cr), "ordered cell orbits", len(pr), flush=True)
    for (x,) in cr:
        rows = local(name,(x,))
        t = defaultdict(int)
        for d,q in rows:
            t[d] |= 1 << q
        seeds.setdefault(freeze(t),(name,x))
        for p in perms:
            t = defaultdict(int)
            for d,q in rows:
                for old,_ in compatible[reorder(q,p)]:
                    t[d] |= 1 << old
            ends.setdefault(freeze(t),(name,x,p))
    for x,y in pr:
        rows = local(name,(x,y))
        for p in perms:
            left = [g[x][i] for i in p]
            right = g[y]
            # Each shared vertex acquires the load of its incoming edge
            # before its outgoing port is exposed.
            increment = [sum(2 << (2*j) for j,v in enumerate(right)
                             if v in left and (eq >> left.index(v)) & 1)
                         for eq in range(8)]
            t = defaultdict(lambda: [0]*64)
            for d,l,r in rows:
                for old,eq in compatible[reorder(l,p)]:
                    out = r + increment[eq]
                    assert out < 64 and not (r & increment[eq])
                    t[d][old] |= 1 << out
            cells.setdefault(freeze({d:intern(r) for d,r in t.items()}),
                             (name,x,y,p))
print("distinct initial tables, closure operators, extension operators, relations:",
      len(seeds), len(ends), len(cells), len(relations), flush=True)

@lru_cache(maxsize=150000)
def image(r, mask):
    a = relations[r]
    out = 0
    while mask:
        bit = mask & -mask
        out |= a[bit.bit_length()-1]
        mask ^= bit
    return out

def extend(table, op):
    t = defaultdict(int)
    for d,mask in table:
        for e,r in op:
            m = image(r,mask)
            if m:
                t[d+e] |= m
    return freeze(t)

def spectrum(table,end):
    return tuple(sorted({d+e for d,m in table for e,n in end if m & n}))

def reconstruct(seed, path, end):
    blocks = [(seed[0],(seed[1],))] + [(n,(x,y)) for n,x,y,p in path]
    blocks.append((end[0],(end[1],)))
    edges, prev, size = [], None, 0
    for i,(name,removed) in enumerate(blocks):
        g = graphs[name]
        keep = [v for v in range(len(g)) if v not in removed]
        ix = {v:size+j for j,v in enumerate(keep)}
        size += len(keep)
        edges.extend((ix[u],ix[v]) for u in keep for v in g[u] if u<v and v in ix)
        if prev is not None:
            p = (path[i-1] if i<=len(path) else end)[-1]
            edges.extend((prev[j],ix[g[removed[0]][p[j]]]) for j in range(3))
        prev = tuple(ix[v] for v in g[removed[-1]])
    return make_graph(size,edges)

def audit(frontier, depth):
    hist, examples = Counter(), {}
    for table,(seed,path) in frontier.items():
        for end,spec in ends.items():
            ds = spectrum(table,end)
            assert ds == tuple(-v for v in reversed(ds))
            hist[ds] += 1
            examples.setdefault(ds,(seed,path,spec))
            if 0 not in ds and 2 not in ds:
                g = reconstruct(seed,path,spec)
                n = len(g)
                independent = []
                for k in (n//2,n//2+1):
                    cnf = list(clauses(g)) + CardEnc.equals(
                        lits=list(range(1,n+1)),bound=k,top_id=n).clauses
                    with Solver(name="g4",bootstrap_with=cnf) as s:
                        independent.append(s.solve())
                print("APPARENT FAILURE", seed,path,spec,"spectrum",ds,
                      "edges",[(i,j) for i,a in enumerate(g) for j in a if i<j],
                      "SAT at target counts",independent,flush=True)
                raise SystemExit
    print("cells",depth,"distinct open tables",len(frontier),"closures",
          sum(hist.values()),"with D=0",sum(v for s,v in hist.items() if 0 in s),
          "only |D|=2 among targets",sum(v for s,v in hist.items() if 0 not in s),
          "distinct spectra",len(hist),"most frequent",hist.most_common(5),flush=True)
    return hist,examples

f0 = {t:(w,()) for t,w in seeds.items()}
h0,ex0 = audit(f0,0)
f1 = {}
for t,(seed,path) in f0.items():
    for op,w in cells.items():
        f1.setdefault(extend(t,op),(seed,(w,)))
h1,ex1 = audit(f1,1)

folder = tempfile.mkdtemp(prefix="three-port-")
dest = os.path.join(folder,"exact.pkl.gz")
with gzip.open(dest,"wb") as file:
    pickle.dump((graphs,seeds,ends,cells,relations,f0,f1,h0,h1,ex0,ex1),file)
print("checkpoint",dest,flush=True)
```
