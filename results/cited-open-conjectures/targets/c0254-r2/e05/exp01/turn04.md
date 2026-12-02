```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc

# Keep Petersen provenance: a bisection failure in an AAA-only basis table
# need not occur in any chain that actually contains Petersen.
perms = list(permutations(range(3)))

def graph(n, edges):
    g = [set() for _ in range(n)]
    for i,j in edges:
        assert i != j and j not in g[i]
        g[i].add(j)
        g[j].add(i)
    assert all(len(s) == 3 for s in g)
    return tuple(tuple(sorted(s)) for s in g)

pairs = list(combinations(range(5), 2))
P = graph(10, [(i,j) for i,j in combinations(range(10), 2)
               if set(pairs[i]).isdisjoint(pairs[j])])
pg = []
for k in range(4):
    p = list(range(5))
    p[k],p[k+1] = p[k+1],p[k]
    pg.append(tuple(pairs.index(tuple(sorted((p[i],p[j])))) for i,j in pairs))
edges,ag = [],[]
for b in range(3):
    a = 1+7*b
    edges += [(a+i,a+j) for i in range(3) for j in range(3,6) if (i,j)!=(0,3)]
    edges += [(a,a+6),(a+3,a+6),(0,a+6)]
    for swaps in (((1,2),),((4,5),),((0,3),(1,4),(2,5))):
        p = list(range(22))
        for i,j in swaps:
            p[a+i],p[a+j] = p[a+j],p[a+i]
        ag.append(tuple(p))
for b in range(2):
    p = list(range(22))
    for j in range(7):
        a = 1+7*b+j
        p[a],p[a+7] = p[a+7],p[a]
    ag.append(tuple(p))
G = {"P":P,"A":graph(22,edges)}
gens = {"P":pg,"A":ag}

def reps(name,k):
    g = G[name]
    todo = ({(i,) for i in range(len(g))} if k == 1 else
            {(i,j) for i in range(len(g)) for j in range(len(g))
             if i != j and j not in g[i]})
    for p in gens[name]:
        assert all({p[j] for j in g[i]} == set(g[p[i]]) for i in range(len(g)))
    while todo:
        t = min(todo)
        todo.remove(t)
        stack = [t]
        while stack:
            a = stack.pop()
            for p in gens[name]:
                b = tuple(p[i] for i in a)
                if b in todo:
                    stack.append(b)
                    todo.remove(b)
        yield t

def local(name,removed):
    # Independent exhaustive enumeration: start with all 2^n assignments
    # and remove each forbidden monochromatic triple by a bit-mask filter.
    g = G[name]
    keep = [i for i in range(len(g)) if i not in removed]
    ix = {i:j for j,i in enumerate(keep)}
    adj = [[ix[v] for v in g[i] if v in ix] for i in keep]
    ports = [tuple(ix[v] for v in g[x]) for x in removed]
    masks = np.arange(1 << len(keep), dtype=np.uint32)
    for i,ns in enumerate(adj):
        for j,k in combinations(ns,2):
            t = (1<<i) | (1<<j) | (1<<k)
            s = masks & t
            masks = masks[(s != t) & (s != 0)]
    rows = set()
    for m in map(int,masks):
        c = [(m>>i)&1 for i in range(len(keep))]
        load = [sum(c[i]==c[v] for v in ns) for i,ns in enumerate(adj)]
        assert max(load) <= 1
        rows.add((2*m.bit_count()-len(keep), *(
            sum((c[v]+2*load[v])<<(2*i) for i,v in enumerate(port))
            for port in ports)))
    return rows

@lru_cache(None)
def reorder(q,p):
    return sum(((q>>(2*j))&3)<<(2*i) for i,j in enumerate(p))

fit = [[] for _ in range(64)]
for q in range(64):
    for old in range(64):
        eq = (~(q ^ old)) & 21
        if not ((eq << 1) & (q | old)):
            fit[q].append((old,eq))

freeze = lambda t: tuple(sorted(t.items()))
base,ends,ops = {},{},{}
for name,g in G.items():
    print(name,"unpunctured spectrum",sorted(d for d, in local(name,())),flush=True)
    for (x,) in reps(name,1):
        rows = local(name,(x,))
        t = defaultdict(int)
        for d,q in rows:
            t[d] |= 1<<q
        base.setdefault((name,freeze(t)),(name,x))
        for p in perms:
            t = defaultdict(int)
            for d,q in rows:
                for old,_ in fit[reorder(q,p)]:
                    t[d] |= 1<<old
            ends.setdefault((name,freeze(t)),(name,x,p))
    for x,y in reps(name,2):
        rows = local(name,(x,y))
        for p in perms:
            left = [g[x][j] for j in p]
            shared = [(i,left.index(v)) for i,v in enumerate(g[y]) if v in left]
            t = defaultdict(lambda:[0]*64)
            for d,l,r in rows:
                for old,eq in fit[reorder(l,p)]:
                    inc = sum(2<<(2*i) for i,j in shared if eq & (1<<(2*j)))
                    assert not (r & inc)
                    t[d][old] |= 1<<(r|inc)
            op = freeze({d:tuple(a) for d,a in t.items()})
            ops.setdefault((name,op),(name,x,y,p))

print("by origin (initial, end, cell)",
      {n:tuple(sum(k[0]==n for k in m) for m in (base,ends,ops)) for n in G},
      flush=True)
relations = list(dict.fromkeys(r for _,op in ops for _,r in op))
rindex = {r:i for i,r in enumerate(relations)}
operators = [(name,tuple((d,rindex[r]) for d,r in op),w)
             for (name,op),w in ops.items()]

@lru_cache(maxsize=180000)
def image(i,m):
    r,y = relations[i],0
    while m:
        b = m & -m
        y |= r[b.bit_length()-1]
        m ^= b
    return y

def extend(t,op):
    out = defaultdict(int)
    for d,m in t:
        for e,r in op:
            a = image(r,m)
            if a:
                out[d+e] |= a
    return freeze(out)

def subset(s,td):
    return all(not (a & ~td.get(d,0)) for d,a in s)

def minimize(front):
    out = {}
    for t in sorted(front,key=lambda t:(sum(a.bit_count() for _,a in t),t)):
        td = dict(t)
        if not any(subset(s,td) for s in out):
            out[t] = front[t]
    return out

def direct(w,end):
    seed,path = w
    blocks = [(seed[0],(seed[1],),None)]
    blocks.extend((n,(x,y),p) for n,x,y,p in path)
    blocks.append((end[0],(end[1],),end[2]))
    edges,n,prev = [],0,None
    for name,removed,p in blocks:
        g = G[name]
        ix = {i:n+j for j,i in enumerate(i for i in range(len(g)) if i not in removed)}
        n += len(ix)
        edges.extend((ix[i],ix[j]) for i in ix for j in g[i] if j in ix and i<j)
        if prev is not None:
            edges.extend((prev[j],ix[g[removed[0]][p[j]]]) for j in range(3))
        prev = tuple(ix[j] for j in g[removed[-1]])
    adj = graph(n,edges)
    cnf = []
    for i,ns in enumerate(adj):
        for j,k in combinations(ns,2):
            c = [i+1,j+1,k+1]
            cnf.extend([c,[-v for v in c]])
    answers = []
    for k in (n//2,n//2+1):
        eq = CardEnc.equals(list(range(1,n+1)),bound=k,top_id=n)
        with Solver(name="g4",bootstrap_with=cnf+eq.clauses) as s:
            answers.append(s.solve())
            if answers[-1]:
                black = {i-1 for i in s.get_model() if 0<i<=n}
                assert len(black)==k and all(sum((u in black)==(v in black) for v in ns)<=1
                                             for u,ns in enumerate(adj))
    return n,answers,edges

basis = [{},{}]
for (name,t),w in base.items():
    basis[name=="P"][t] = (w,())
for step in range(1,21):
    nxt = [dict(b) for b in basis]
    for flag,b in enumerate(basis):
        for t,(seed,path) in b.items():
            for n,op,w in operators:
                nxt[flag or n=="P"].setdefault(extend(t,op),(seed,path+(w,)))
    nxt = [minimize(b) for b in nxt]
    print("round",step,"AAA-only / contains-P basis sizes",list(map(len,nxt)),flush=True)
    if all(a.keys()==b.keys() for a,b in zip(basis,nxt)):
        break
    basis = nxt
else:
    raise RuntimeError("no fixed point")

for (name,t),_ in base.items():
    assert any(subset(s,dict(t)) for s in basis[name=="P"])
checks,hist,examples = Counter(),Counter(),{}
for flag,b in enumerate(basis):
    for t,w in b.items():
        for name,op,_ in operators:
            f = bool(flag or name=="P")
            u = dict(extend(t,op))
            assert any(subset(s,u) for s in basis[f])
            checks[(bool(flag),name)] += 1
        for (name,end),label in ends.items():
            f = bool(flag or name=="P")
            ds = tuple(sorted({d+e for d,m in t for e,a in end if m&a}))
            assert ds == tuple(-v for v in reversed(ds))
            hist[(f,0 in ds,2 in ds)] += 1
            if 0 not in ds and (f or 2 not in ds):
                examples.setdefault((f,ds),(w,label))
print("extension checks by (prefix contains P, cell name)",dict(checks))
print("basis cap tests by (whole chain contains P, has D=0, has D=2)",dict(hist))
for (f,ds),(w,end) in examples.items():
    n,sat,edges = direct(w,end)
    print("exception: contains P",f,"spectrum",ds,"chain",w,end,"order",n,
          "SAT at n/2,n/2+1",sat,"edges if actual counterexample",edges if not any(sat) else None)
```
