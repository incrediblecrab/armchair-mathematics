```python
import gzip, os, pickle, time
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from pysat.solvers import Solver
from pysat.card import CardEnc

src = "/tmp/three-port-7kmqibhx/exact.pkl.gz"
with gzip.open(src, "rb") as f:
    graphs,seeds,ends,cells,relations,f0,f1,h0,h1,ex0,ex1 = pickle.load(f)

@lru_cache(maxsize=180000)
def image(r,m):
    row = relations[r]
    out = 0
    while m:
        b = m & -m
        out |= row[b.bit_length()-1]
        m ^= b
    return out

def extend(t,op):
    out = defaultdict(int)
    for d,m in t:
        for e,r in op:
            v = image(r,m)
            if v:
                out[d+e] |= v
    return tuple(sorted(out.items()))

def spectrum(t,end):
    return tuple(sorted({d+e for d,m in t for e,v in end if m & v}))

def certify(w,end):
    seed,path = w
    blocks = [(seed[0],(seed[1],),None)]
    blocks.extend((n,(x,y),p) for n,x,y,p in path)
    blocks.append((end[0],(end[1],),end[2]))
    edges,prev,n = [],None,0
    for name,deleted,p in blocks:
        g = graphs[name]
        ix = {v:n+i for i,v in enumerate(v for v in range(len(g)) if v not in deleted)}
        n += len(ix)
        edges.extend((ix[u],ix[v]) for u in ix for v in g[u] if u<v and v in ix)
        if p is not None:
            edges.extend((prev[i],ix[g[deleted[0]][p[i]]]) for i in range(3))
        prev = tuple(ix[v] for v in g[deleted[-1]])
    adj = [set() for _ in range(n)]
    for i,j in edges:
        assert i!=j and j not in adj[i]
        adj[i].add(j)
        adj[j].add(i)
    assert all(len(a)==3 for a in adj)
    clauses = []
    for i,a in enumerate(adj,1):
        for u,v in combinations(a,2):
            c = [i,u+1,v+1]
            clauses.extend([c,[-x for x in c]])
    answers = []
    for k in (n//2,n//2+1):
        eq = CardEnc.equals(list(range(1,n+1)),bound=k,top_id=n)
        with Solver(name="g4",bootstrap_with=clauses+eq.clauses) as s:
            answers.append(s.solve())
    print("CANDIDATE",w,end,"order",n,"edges",edges,
          "SAT at n/2,n/2+1",answers,flush=True)
    raise SystemExit

def audit(front):
    hist,exc = Counter(),{}
    for t,w in front.items():
        for end,label in ends.items():
            ds = spectrum(t,end)
            assert ds == tuple(-v for v in reversed(ds))
            hist[ds] += 1
            if 0 not in ds:
                exc.setdefault(ds,(w,label))
                if 2 not in ds:
                    certify(w,label)
    return hist,exc

def children(front):
    out = {}
    for t,(seed,path) in front.items():
        for op,w in cells.items():
            u = extend(t,op)
            if u not in out:
                out[u] = (seed,path+(w,))
    return out

def contained(t,ud):
    return all(not (m & ~ud.get(d,0)) for d,m in t)

def minimize(front):
    retained = {}
    for t in sorted(front,key=lambda t:(sum(m.bit_count() for _,m in t),t)):
        td = dict(t)
        if not any(contained(s,td) for s in retained):
            retained[t] = front[t]
    return retained

def summary(h):
    return (sum(h.values()),sum(v for ds,v in h.items() if 0 in ds),
            sum(v for ds,v in h.items() if 0 not in ds),len(h))

f2 = children(f1)
h2,ex2 = audit(f2)
print("two cells: open tables",len(f2),
      "(closures, balanced, quasi-only, spectra)",summary(h2),
      "exceptions",ex2,flush=True)

# Every retained table is an EXACT table with a construction witness.
# Subset is tested at the identical D and all 64 identical ordered states.
# Extension preserves subset, and any closing coloring of a subset suffices.
pool = {**f2,**f1,**f0}
basis = minimize(pool)
print("initial all-depth basis",len(basis),flush=True)
fixed = False
start = time.monotonic()
for step in range(1,21):
    nxt = children(basis)
    h,ex = audit(nxt)
    new = minimize({**nxt,**basis})
    print("basis round",step,"inputs",len(basis),"distinct images",len(nxt),
          "closure stats",summary(h),"new basis",len(new),flush=True)
    if new.keys()==basis.keys():
        fixed = True
        break
    basis = new
    if len(basis)>1500 or time.monotonic()-start>160:
        break

if fixed:
    assert all(any(contained(s,dict(t)) for s in basis) for t in f0)
    hits = Counter()
    for t in basis:
        for op in cells:
            ud = dict(extend(t,op))
            s = next(s for s in basis if contained(s,ud))
            hits[s] += 1
    hb,eb = audit(basis)
    print("INDUCTIVE COVER: seeds",len(f0),"basis",len(basis),
          "checked ordered extensions",sum(hits.values()),
          "basis cap tests",summary(hb),
          "basis witness depths",dict(Counter(len(w[1]) for w in basis.values())),
          "basis volumes",sorted(sum(m.bit_count() for d,m in t) for t in basis),
          flush=True)

dest = os.path.join(os.path.dirname(src),"coverage.pkl.gz")
with gzip.open(dest,"wb") as f:
    pickle.dump((f2,h2,ex2,basis,fixed),f)
print("checkpoint",dest,flush=True)
```
