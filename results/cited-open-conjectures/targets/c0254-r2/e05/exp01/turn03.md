```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc

start = monotonic()
P3 = list(permutations(range(3)))

def graph(n, edges):
    g = [set() for _ in range(n)]
    for a,b in edges:
        assert a != b and b not in g[a]
        g[a].add(b)
        g[b].add(a)
    assert all(len(s) == 3 for s in g)
    return tuple(tuple(sorted(s)) for s in g)

pairs = list(combinations(range(5), 2))
P = graph(10, [(i,j) for i,j in combinations(range(10),2)
               if set(pairs[i]).isdisjoint(pairs[j])])
pg = []
for k in range(4):
    p = list(range(5))
    p[k],p[k+1] = p[k+1],p[k]
    pg.append(tuple(pairs.index(tuple(sorted((p[i],p[j])))) for i,j in pairs))
E,ag = [],[]
for b in range(3):
    a = 1+7*b
    E += [(a+i,a+j) for i in range(3) for j in range(3,6) if (i,j)!=(0,3)]
    E += [(a,a+6),(a+3,a+6),(0,a+6)]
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
G = {"P":P, "A":graph(22,E)}
gens = {"P":pg,"A":ag}

def reps(name,k):
    g = G[name]
    todo = ({(i,) for i in range(len(g))} if k==1 else
            {(i,j) for i in range(len(g)) for j in range(len(g))
             if i!=j and j not in g[i]})
    for p in gens[name]:
        assert all({p[j] for j in g[i]} == set(g[p[i]]) for i in range(len(g)))
    while todo:
        root = min(todo)
        todo.remove(root)
        stack = [root]
        while stack:
            t = stack.pop()
            for p in gens[name]:
                u = tuple(p[i] for i in t)
                if u in todo:
                    todo.remove(u)
                    stack.append(u)
        yield root

def clauses(g):
    for i,ns in enumerate(g):
        for j,k in combinations(ns,2):
            c = [i+1,j+1,k+1]
            yield c
            yield [-u for u in c]

def local(name,deleted):
    g = G[name]
    V = [v for v in range(len(g)) if v not in deleted]
    ix = {v:i for i,v in enumerate(V)}
    adj = [[ix[j] for j in g[v] if j in ix] for v in V]
    ports = [tuple(ix[j] for j in g[x]) for x in deleted]
    rows = set()
    with Solver(name="g3",bootstrap_with=list(clauses(adj))) as s:
        for i in range(1,len(V)+1):
            s.add_clause([i,-i])
        for model in s.enum_models():
            black = {i-1 for i in model if i>0}
            load = [sum((i in black)==(j in black) for j in ns)
                    for i,ns in enumerate(adj)]
            assert max(load)<=1
            q = [sum((int(i in black)+2*load[i]) << (2*h)
                     for h,i in enumerate(port)) for port in ports]
            rows.add((2*len(black)-len(V),*q))
    assert rows and all((-d,*(a^21 for a in q)) in rows for d,*q in rows)
    return rows

@lru_cache(None)
def reorder(q,p):
    return sum(((q>>(2*j))&3) << (2*i) for i,j in enumerate(p))

compat = [[] for _ in range(64)]
for left in range(64):
    for old in range(64):
        eq = 0
        for i in range(3):
            a,b = (left>>(2*i))&3,(old>>(2*i))&3
            if (a^b)&1:
                continue
            if (a|b)&2:
                break
            eq |= 1<<i
        else:
            compat[left].append((old,eq))

def freeze(m):
    return tuple(sorted(m.items()))

relations,ids = [],{}
def intern(r):
    r = tuple(r)
    if r not in ids:
        ids[r] = len(relations)
        relations.append(r)
    return ids[r]

f0,ends,ops = {},{},{}
for name,g in G.items():
    for (x,) in reps(name,1):
        rows = local(name,(x,))
        t = defaultdict(int)
        for d,q in rows:
            t[d] |= 1<<q
        f0.setdefault(freeze(t),((name,x),()))
        for p in P3:
            t = defaultdict(int)
            for d,q in rows:
                for old,_ in compat[reorder(q,p)]:
                    t[d] |= 1<<old
            ends.setdefault(freeze(t),(name,x,p))
    for x,y in reps(name,2):
        rows = local(name,(x,y))
        for p in P3:
            left = [g[x][i] for i in p]
            inc = [sum(2<<(2*j) for j,v in enumerate(g[y])
                       if v in left and (eq>>left.index(v))&1) for eq in range(8)]
            t = defaultdict(lambda:[0]*64)
            for d,l,r in rows:
                for old,eq in compat[reorder(l,p)]:
                    assert not (r & inc[eq])
                    t[d][old] |= 1<<(r+inc[eq])
            ops.setdefault(freeze({d:intern(a) for d,a in t.items()}),(name,x,y,p))
assert (len(f0),len(ends),len(ops),len(relations)) == (5,11,75,261)

@lru_cache(maxsize=200000)
def image(r,m):
    a,out = relations[r],0
    while m:
        b = m & -m
        out |= a[b.bit_length()-1]
        m ^= b
    return out

def extend(t,op):
    out = defaultdict(int)
    for d,m in t:
        for e,r in op:
            v = image(r,m)
            if v:
                out[d+e] |= v
    return freeze(out)

def children(front):
    out = {}
    for t,(seed,path) in front.items():
        for op,w in ops.items():
            u = extend(t,op)
            if u not in out:
                out[u] = (seed,path+(w,))
    return out

def rebuild(w,end):
    seed,path = w
    blocks = [(seed[0],(seed[1],),None)]
    blocks.extend((n,(x,y),p) for n,x,y,p in path)
    blocks.append((end[0],(end[1],),end[2]))
    edges,prev,n = [],None,0
    for name,deleted,p in blocks:
        g = G[name]
        ix = {v:n+i for i,v in enumerate(v for v in range(len(g)) if v not in deleted)}
        n += len(ix)
        edges.extend((ix[u],ix[v]) for u in ix for v in g[u] if u<v and v in ix)
        if p is not None:
            edges.extend((prev[j],ix[g[deleted[0]][p[j]]]) for j in range(3))
        prev = tuple(ix[v] for v in g[deleted[-1]])
    return graph(n,edges)

def independent(w,end):
    g = rebuild(w,end)
    n = len(g)
    cnf = list(clauses(g))
    vals = []
    for k in (n//2,n//2+1):
        eq = CardEnc.equals(list(range(1,n+1)),bound=k,top_id=n)
        with Solver(name="g4",bootstrap_with=cnf+eq.clauses) as s:
            if not s.solve():
                vals.append(None)
            else:
                black = {i-1 for i in s.get_model() if 0<i<=n}
                assert len(black)==k and all(sum((u in black)==(v in black) for v in ns)<=1
                                              for u,ns in enumerate(g))
                vals.append(sorted(black))
    return n,vals

def audit(front,label):
    hist,exc = Counter(),{}
    for t,w in front.items():
        for end,v in ends.items():
            ds = tuple(sorted({d+e for d,m in t for e,n in end if m & n}))
            assert ds == tuple(-x for x in reversed(ds))
            hist[ds] += 1
            if 0 not in ds:
                exc.setdefault(ds,(w,v))
                if 2 not in ds:
                    print("FAILURE",w,v,ds,independent(w,v),
                          "adjacency",rebuild(w,v),flush=True)
                    raise SystemExit
    print(label,"open",len(front),"closures",sum(hist.values()),
          "D=0",sum(v for ds,v in hist.items() if 0 in ds),
          "quasi-only",sum(v for ds,v in hist.items() if 0 not in ds),
          "spectra",len(hist),"elapsed",round(monotonic()-start,1),flush=True)
    return exc

def contained(t,ud):
    return all(not (m & ~ud.get(d,0)) for d,m in t)

def minimize(front):
    kept = {}
    for t in sorted(front,key=lambda a:(sum(m.bit_count() for _,m in a),a)):
        td = dict(t)
        if not any(contained(s,td) for s in kept):
            kept[t] = front[t]
    return kept

audit(f0,"depth 0")
f1 = children(f0)
e1 = audit(f1,"depth 1")
for ds,(w,v) in e1.items():
    print("depth 1 quasi-only representative",ds,w,v,independent(w,v),flush=True)
f2 = children(f1)
e2 = audit(f2,"depth 2")
print("depth 2 quasi-only representatives",e2,flush=True)
basis = minimize({**f2,**f1,**f0})
for step in range(1,21):
    nxt = children(basis)
    new = minimize({**nxt,**basis})
    print("inclusion round",step,"basis",len(basis),"distinct images",len(nxt),
          "next basis",len(new),flush=True)
    if new.keys()==basis.keys():
        assert all(any(contained(s,dict(t)) for s in basis) for t in f0)
        cover = Counter()
        for t in basis:
            for op in ops:
                ud = dict(extend(t,op))
                cover[next(s for s in basis if contained(s,ud))] += 1
        audit(basis,"INDUCTIVE BASIS")
        print("all-depth checks: initial",len(f0),"extensions",sum(cover.values()),
              "basis digest",sha256(repr(sorted(basis)).encode()).hexdigest(),flush=True)
        for t,w in basis.items():
            print("basis witness",w,"states",sum(m.bit_count() for d,m in t),
                  "rows",[(d,format(m,"016x")) for d,m in t],flush=True)
        break
    audit(new,"new basis")
    basis = new
    if monotonic()-start>210:
        print("budget reached before inductive closure",flush=True)
        break
```
