```python
from itertools import combinations
from functools import lru_cache
from time import monotonic
import numpy as np
from pysat.solvers import Minisat22

start = monotonic()
I = range(9)
F = 511
V = (1 << 18) - 1
# One orientation of each forest edge; labels here are zero-based.
edges = [(0,1),(2,1),(3,1),(3,4),(5,6),(7,6),(7,8)]
heavy = [(9+i,j) for i,j in edges] + [(9+j,i) for i,j in edges]
hd = [sum(i in e for e in edges) for i in I]
cols = [4-x for x in hd]
pc = np.array([i.bit_count() for i in range(512)], dtype=np.int16)
m = np.arange(512, dtype=np.int16)
cross = np.zeros((512,512), dtype=np.int16)
eid = np.zeros_like(cross)
# Rows are C=R intersect X, columns E=L intersect Y (index masks).
for h,(u,v) in enumerate(heavy):
    hit = (((m >> v) & 1)[:,None] * ((m >> (u-9)) & 1)[None,:])
    cross += hit
    eid += (h+1)*hit
hn = np.array([sum(1<<j for j in I if any(
    (a == j and s >> b & 1) or (b == j and s >> a & 1)
    for a,b in edges)) for s in range(512)], dtype=np.int16)
groups = []
for sx in range(512):
    nx = sx.bit_count()
    if nx > 2:
        continue
    for sy in np.flatnonzero(pc == 2-nx):
        sy = int(sy)
        cs = m[(m & sx) == 0]
        es = m[(m & sy) == 0]
        cs = cs[pc[hn[cs]] + nx >= 3]
        es = es[pc[hn[es]] + 2-nx >= 3]
        ix = np.ix_(cs, es)
        ii,jj = np.nonzero((cross[ix] == 1) & (eid[ix] <= 7))
        c,e = cs[ii],es[jj]
        a,b = F ^ sx ^ c, F ^ sy ^ e
        ok = np.ones(c.shape, dtype=bool)
        for j in I:
            forbid = np.where((c >> j)&1, a, 0) | np.where((e >> j)&1, b, 0)
            ok &= (8-pc[forbid] >= cols[j])
        groups.append(tuple(t[ok] for t in (a,b,c,e,eid[c,e])) +
                      (np.full(int(ok.sum()),nx,dtype=np.int16),))
A,B,C,E,H,NX = map(np.concatenate, zip(*groups))
del groups
print("partitions after case-independent necessary tests:", len(A), flush=True)

def bits(s):
    while s:
        x = s & -s
        yield x.bit_length()-1
        s ^= x

def pid(i,j):
    return 1+9*i+j

def exact(lits,n):
    return ([list(-x for x in q) for q in combinations(lits,n+1)] +
            [list(q) for q in combinations(lits,len(lits)-n+1)])

def masks_for(b,d):
    inter = [(0,b),(b,0),(b,4),(4,b),(d,d)]
    rows = [3-sum(i==v for v,w in inter) for i in I]
    fn = np.array([sum(1<<j for j in I if any(
        y==j and s>>x&1 for x,y in inter)) for s in range(512)],dtype=np.int16)
    ok = ((fn[A] & B) == 0)
    ok &= ((A == 0) | (pc[fn[A]]+NX >= 3))
    ok &= ((B == 0) | (pc[fn[B]]+2-NX >= 3))
    for i in I:
        forbid = np.where((A>>i)&1,C,0) | np.where((B>>i)&1,E,0)
        ok &= (8-pc[forbid] >= rows[i])
    by = [set() for _ in edges]
    for a,bm,c,e,h in zip(*(v[ok].tolist() for v in (A,B,C,E,H))):
        f = sum(((c if a>>i&1 else 0) | (e if bm>>i&1 else 0)) << (9*i)
                for i in I)
        by[h-1].add(f)
    # A weaker prohibition already suffices to realize that arc's cut.
    minimal = []
    for fs in by:
        keep = []
        for f in sorted(fs,key=lambda x:(x.bit_count(),x)):
            if not any((g & f) == g for g in keep):
                keep.append(f)
        minimal.append(keep)
    return rows,inter,minimal

Ds = [sum(1<<v for v in s) for n in range(3) for s in combinations(range(18),n)]
assert len(Ds)==172

def reach(g,seed,alive):
    seen = todo = seed
    while todo:
        t = todo & -todo
        todo ^= t
        new = g[t.bit_length()-1] & alive & ~seen
        todo |= new
        seen |= new
    return seen

def adjacency(P,inter):
    g = [0]*18
    rev = [0]*18
    def arc(x,y):
        g[x] |= 1<<y
        rev[y] |= 1<<x
    for u,v in heavy:
        arc(u,v)
    for i,j in inter:
        arc(i,9+j)
    for i,r in enumerate(P):
        for j in bits(r):
            arc(i,j)
            arc(9+j,9+i)
    assert all(g[i].bit_count()==3 and rev[i].bit_count()==4 and
               g[9+i].bit_count()==4 and rev[9+i].bit_count()==3 for i in I)
    return g,rev

def defects(g,rev):
    cuts = set()
    for s in Ds:
        alive = V ^ s
        seed = alive & -alive
        for direction,graph in enumerate((g,rev)):
            l = reach(graph,seed,alive)
            if l != alive:
                r = alive ^ l
                if direction:
                    l,r = r,l
                # No selected or fixed arc crosses. Every strong completion
                # must select at least one of these interior variables.
                mask = sum((((r & F) if l>>i&1 else 0) |
                            ((l>>9) if r>>(9+i)&1 else 0)) << (9*i)
                           for i in I)
                cuts.add(mask)
    return cuts

def certify(P,inter):
    g,rev = adjacency(P,inter)
    assert not defects(g,rev)
    out = []
    for u,v in heavy:
        g[u] ^= 1<<v
        w = next((list(bits(s)) for s in Ds if not s & ((1<<u)|(1<<v))
                  and not (reach(g,1<<u,V^s)>>v & 1)),None)
        g[u] ^= 1<<v
        out.append(w)
    assert all((out[i] is None)==(out[i+7] is None) for i in range(7))
    return out

@lru_cache(maxsize=50000)
def forbidden(f):
    return tuple(-(1+x) for x in bits(f))

def run(b,d):
    rows,inter,cat = masks_for(b,d)
    base = []
    for i in I:
        base += exact([pid(i,j) for j in I if j!=i],rows[i])
        base += exact([pid(j,i) for j in I if j!=i],cols[i])
    var = 88
    marks = list(range(82,89))
    for z,fs in zip(marks,cat):
        sel = []
        for f in fs:
            var += 1
            sel.append(var)
            for neg in forbidden(f):
                base.append([-var,neg])
        base.append([-z]+sel)
    learnt = set()
    log = []
    best = None
    until = min(start+278,monotonic()+15)
    for k in range(7,-1,-1):
        need = [list(q) for q in combinations(marks,8-k)]
        with Minisat22(bootstrap_with=base+need) as sat:
            for f in learnt:
                sat.add_clause([x+1 for x in bits(f)])
            nreject = 0
            status = None
            while monotonic()<until:
                sat.conf_budget(6000)
                status = sat.solve_limited()
                if status is None:
                    continue
                if not status:
                    break
                model = set(sat.get_model())
                P = [sum(1<<j for j in I if j!=i and pid(i,j) in model) for i in I]
                cuts = defects(*adjacency(P,inter))
                if not cuts:
                    w = certify(P,inter)
                    score = sum(t is not None for t in w[:7])
                    assert score>=k
                    best = (score,P,w)
                    break
                nreject += 1
                for f in cuts:
                    assert f not in learnt
                    sat.add_clause([x+1 for x in bits(f)])
                learnt.update(cuts)
                status = None
            log.append((k,"STRONG" if best else "UNSAT" if status is False else "LIMIT",nreject))
        if best or monotonic()>=until:
            break
    print("b,d",b+1,d+1,"catalog",list(map(len,cat)),"search",log,
          "attainer",best,"elapsed",round(monotonic()-start,1),flush=True)

# The omitted cases are the images under 6<->9, 7<->8 on both classes.
for b in (5,6):
    for d in I:
        if d not in (0,b,4) and monotonic()<start+275:
            run(b,d)
```
