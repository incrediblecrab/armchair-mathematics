```python
# Can every sufficiently long word on three active rails be shortened?
# A successful local replacement works for arbitrary exterior caps and
# arbitrary operations before and after the replaced interval. Allow an
# independent permutation of the three rails at each end of the interval.
import itertools, time
from functools import lru_cache
from collections import Counter, defaultdict
from pysat.solvers import Minisat22

start = time.monotonic()
limit = 210
ops = ((0,1),(0,2),(1,2))
radii = (1,1,2,3)
railperms = tuple(itertools.permutations(range(3)))
letterperms = [tuple(ops.index(tuple(sorted((p[i],p[j])))) for i,j in ops) for p in railperms]

@lru_cache(None)
def canon(w):
    return min(tuple(p[c] for c in t) for t in (w,w[::-1]) for p in letterperms)

def prepare(w):
    rails = [[] for _ in range(3)]
    edges = []
    for k,c in enumerate(w):
        i,j = ops[c]
        edges.append((2*k,2*k+1))
        for a,u in ((i,2*k),(j,2*k+1)):
            if rails[a]:
                edges.append((rails[a][-1],u))
            rails[a].append(u)
    active = [r for r in rails if r]
    p = tuple(r[0] for r in active)+tuple(r[-1] for r in active)
    n = 2*len(w)
    ds = [[0 if u==v else 99 for v in range(n)] for u in range(n)]
    for u,v in edges:
        ds[u][v] = ds[v][u] = 1
    for k in range(n):
        for u in range(n):
            if ds[u][k] < 4:
                for v in range(n):
                    ds[u][v] = min(ds[u][v],ds[u][k]+ds[k][v])
    cnf = []
    for u in range(n):
        row = tuple(4*u+c+1 for c in range(4))
        cnf.append(row)
        cnf.extend((-x,-y) for x,y in itertools.combinations(row,2))
        for v in range(u):
            cnf.extend((-row[c],-(4*v+c+1)) for c,r in enumerate(radii) if ds[u][v]<=r)
    geom = tuple(tuple(min(2,ds[u][v]) for v in p) for u in p)
    return n,p,ds,cnf,geom

def swaplow(row):
    return tuple((h^1 if h<2 else h,c,d) for h,c,d in row)

def reference(w):
    n,p,ds,cnf,geom = prepare(w)
    bins = defaultdict(list)
    with Minisat22(bootstrap_with=cnf) as sol:
        while sol.solve():
            m = set(sol.get_model())
            word = tuple(next(c for c in range(4) if 4*u+c+1 in m) for u in range(n))
            sol.add_clause([-(4*u+c+1) for u,c in enumerate(word)])
            row = tuple((word[u],min([2]+[ds[u][v] for v in range(n) if word[v]==2]),
                                 min([3]+[ds[u][v] for v in range(n) if word[v]==3])) for u in p)
            row = min(row,swaplow(row))
            key = tuple(h for h,c,d in row)
            def dom(a,b):
                return all(c>=e and d>=f for (_,c,d),(_,e,f) in zip(a,b))
            rr = bins[key]
            if not any(dom(a,row) for a in rr):
                rr[:] = [a for a in rr if not dom(row,a)]
                rr.append(row)
    rows = sorted(itertools.chain.from_iterable(bins.values()),
                  key=lambda a:(-sum(c+d for h,c,d in a),a))
    return geom,rows

@lru_cache(None)
def matchings(k):
    return tuple(q+tuple(k+v for v in r)
                 for q in itertools.permutations(range(k))
                 for r in itertools.permutations(range(k)))

refs = defaultdict(list)
for d in range(1,5):
    for w in sorted({canon(w) for w in itertools.product(range(3),repeat=d)}):
        geom,rows = reference(w)
        refs[len(geom)].append((w,geom,rows))
print("reference strips by slot count", {k:len(v) for k,v in refs.items()},
      "joint maximal rows", {k:sum(len(x[2]) for x in v) for k,v in refs.items()},flush=True)

queries = comparisons = 0
def shorter(w):
    global queries,comparisons
    n,p,ds,cnf,geom = prepare(w)
    K = len(p)
    lit = {(i,h,c,d):
           (4*u+h+1,)+tuple(-(4*v+k+1) for k,r in ((2,c),(3,d))
                            for v in range(n) if ds[u][v]<r)
           for i,u in enumerate(p) for h in range(4) for c in range(3) for d in range(4)}
    with Minisat22(bootstrap_with=cnf) as sol:
        cache = {}
        def realizes(row):
            global queries
            row = min(row,swaplow(row))
            if row not in cache:
                queries += 1
                cache[row] = sol.solve(assumptions=[l for i,(h,c,d) in enumerate(row) for l in lit[i,h,c,d]])
            return cache[row]
        for old,og,rows in refs[K]:
            if len(old)>=len(w): continue
            for q in matchings(K//2):
                # q maps destination slots to reference slots. A new
                # exterior-to-exterior path of length <=3 could use at
                # most one interior edge between its attachment slots.
                if any(geom[i][j]<og[q[i]][q[j]] for i in range(K) for j in range(i)):
                    continue
                comparisons += 1
                if all(realizes(tuple(row[j] for j in q)) for row in rows):
                    return old,q
    return None

layers = [{()}]
example = {}
for d in range(1,19):
    previous = layers[-1]
    pool = sorted({canon(w+(c,)) for v in previous
                   for w in (v,v[::-1]) for c in range(3)})
    pool = [w for w in pool if canon(w[:-1]) in previous and canon(w[1:]) in previous]
    survivors = set()
    counts = Counter()
    complete = True
    for index,w in enumerate(pool):
        if time.monotonic()-start>limit:
            complete = False
            break
        rule = shorter(w)
        if rule is None:
            survivors.add(w)
        else:
            old,q = rule
            counts[len(old)] += 1
            example.setdefault((len(w),len(old)),(w,old,q))
    print("length",d,"eligible orbits",len(pool),"tested",len(survivors)+sum(counts.values()),
          "irreducible",len(survivors),"reduces to lengths",dict(sorted(counts.items())),
          "first irreducibles",["".join(map(str,w)) for w in sorted(survivors)[:6]],
          "seconds",round(time.monotonic()-start,2),flush=True)
    if not complete:
        print("TRUNCATED; completed local-rule depth",d-1)
        break
    layers.append(survivors)
    if not survivors:
        print("ALL three-rail intervals reduce to length at most",d-1)
        break
print("joint SAT queries",queries,"admissible end maps tested",comparisons)
print("sample successful context-independent certificates (target,source,destination-to-source slots)")
for k in sorted(example)[:16]:
    w,v,q=example[k]
    print("".join(map(str,w)),"".join(map(str,v)),q)
```
