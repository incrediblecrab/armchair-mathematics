```python
from itertools import combinations, product
from functools import lru_cache, reduce
from operator import or_
from collections import defaultdict
import time
import networkx as nx

start = time.monotonic()
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def union(xs):
    return reduce(or_, xs, 0)

def grid(a, b):
    return sum(b << (5*i) for i in bits(a))

# Both internal matrices are represented with the low-degree end as row:
# X uses outgoing rows, Y uses incoming rows (the transpose).
loc = [(p,q) for p in range(32) for q in range(32)
       if not p&q and (31^(p|q)).bit_count() <= 2]
lcross = [tuple(bits(grid(p,q))) for p,q in loc]
cuts = []
nall = 0
for i,(px,qx) in enumerate(loc):
    for j,(qy,py) in enumerate(loc):
        np, nq = px.bit_count()+py.bit_count(), qx.bit_count()+qy.bit_count()
        if np+nq == 8 and min(np,nq) > 0:
            nall += 1
            if min(np,nq) >= 2:
                cuts.append((i,j,grid(px,qy),grid(qx,py)))
assert nall == 11430

def margins(f):
    return (tuple(sum(e//5==i for e in f) for i in range(5)),
            tuple(sum(e%5==j for e in f) for j in range(5)))

fs = {}
for f in combinations(range(25),4):
    if any(len({e//5 for e in t}) == len({e%5 for e in t}) == 3
           for t in combinations(f,3)):
        fs[f] = margins(f)

@lru_cache(maxsize=384)
def mats(fd, hd):
    opts = [[r for r in range(32) if not r&(1<<i) and r.bit_count()==3-fd[i]]
            for i in range(5)]
    # Accumulate column counts in base 8: there are no carries.
    pack = [sum(1<<(3*i) for i in bits(r)) for r in range(32)]
    want = sum((4-d)<<(3*i) for i,d in enumerate(hd))
    last = defaultdict(list)
    for a,b in product(opts[3],opts[4]):
        last[pack[a]+pack[b]].append((a,b))
    rows = [t+z for t in product(*opts[:3])
            for z in last.get(want-sum(pack[r] for r in t),())]
    full = (1<<len(rows))-1
    incidence = [0]*25
    for t,rr in enumerate(rows):
        for i,r in enumerate(rr):
            for j in bits(r):
                incidence[5*i+j] |= 1<<t
    blank = [full ^ union(incidence[e] for e in es) for es in lcross]
    return rows, blank

def verify(rows):
    v = range(10)
    ss = [sum(1<<i for i in t) for k in range(3) for t in combinations(v,k)]
    def reach(rr, s, u):
        seen = front = 1<<u
        while front:
            front = union(rr[i] for i in bits(front)) & ~(seen|s)
            seen |= front
        return seen
    assert all(reach(rows,s,u)==1023^s for s in ss for u in v if not s>>u&1)
    deg = [(sum(r>>i&1 for r in rows),rows[i].bit_count()) for i in v]
    assert deg == [(4,3)]*5+[(3,4)]*5
    w = []
    for u in range(5,10):
        for v1 in bits(rows[u]&31):
            rr = list(rows)
            rr[u] ^= 1<<v1
            for s in ss:
                if s.bit_count()!=2 or s&((1<<u)|(1<<v1)):
                    continue
                p = reach(rr,s,u)
                if not p>>v1&1:
                    q = 1023^(p|s)
                    assert [(a,b) for a in bits(p) for b in bits(rows[a]&q)]==[(u,v1)]
                    w.append((u,v1,tuple(bits(p)),tuple(bits(s))))
                    break
    return w

def solve(hr):
    # hr[y] is the five-bit mask of heavy heads in X.
    h = sum(1<<(5*x+y) for y,r in enumerate(hr) for x in bits(r))
    he = list(bits(h))
    hd, kd = margins(he)
    g = nx.Graph()
    g.add_nodes_from((i,{'side':i//5}) for i in range(10))
    g.add_edges_from((e//5,5+e%5) for e in he)
    autos = [tuple(5*p[e//5]+p[5+e%5]-5 for e in range(25)) for p in
             nx.isomorphism.GraphMatcher(g,g,node_match=lambda a,b:a==b).isomorphisms_iter()]
    groups, seen = defaultdict(list), set()
    for f,m in fs.items():
        if f not in seen:
            groups[m].append(f)
            seen.update(tuple(sorted(p[e] for e in f)) for p in autos)
    assert len(seen)==len(fs)
    ix,iy,fx = [],[],[0]*25
    hc = [0]*10
    lx,ly = [0]*len(loc),[0]*len(loc)
    for i,j,forward,rev in cuts:
        z = h&rev
        if z&(z-1):
            continue
        b = 1<<len(ix)
        ix.append(i); iy.append(j)
        lx[i] |= b; ly[j] |= b
        hc[0 if not z else 1+he.index(z.bit_length()-1)] |= b
        for e in bits(forward):
            fx[e] |= b

    @lru_cache(None)
    def side(fd, xside):
        rows, blank = mats(fd,hd if xside else kd)
        ids = lx if xside else ly
        return rows, blank, union(a for a,b in zip(ids,blank) if b)

    best, example, compatible, tested = -1, None, 0, 0
    for gi,((fd,gd),ff) in enumerate(groups.items()):
        if gi%30==0 and time.monotonic()-start>258:
            return None, (gi,len(groups),best,example)
        xr, xb, xa = side(fd,True)
        yr, yb, ya = side(gd,False)
        nx1,ny = len(xr),len(yr)
        if not nx1 or not ny:
            continue
        compatible += len(ff)*nx1*ny
        base = xa & ya
        board = (1<<(nx1*ny))-1
        block = (1<<ny)-1
        rep = board//block
        xx, yy, rect = {(1<<nx1)-1:board}, {block:board}, {}
        def rectangle(t):
            if t not in rect:
                a,b = xb[ix[t]],yb[iy[t]]
                if a not in xx:
                    xx[a] = sum(block<<(v*ny) for v in bits(a))
                if b not in yy:
                    yy[b] = rep*b
                rect[t] = xx[a]&yy[b]
            return rect[t]
        def region(ids):
            z = 0
            for t in bits(ids):
                z |= rectangle(t)
                if z==board:
                    break
            return z

        for f in ff:
            allowed = base & ~(fx[f[0]]|fx[f[1]]|fx[f[2]]|fx[f[3]])
            private = [a&allowed for a in hc[1:] if a&allowed]
            if len(private)<=best:
                continue
            tested += 1
            strong = board ^ region(allowed&hc[0])
            if not strong:
                continue
            # lev[t] is the bitset of strong completions witnessing >=t arcs.
            lev = [strong]
            for z in private:
                w = region(z)&strong
                if not w:
                    continue
                lev.append(0)
                for t in range(len(lev)-1,0,-1):
                    lev[t] |= lev[t-1]&w
                if not lev[-1]:
                    lev.pop()
            score = len(lev)-1
            if score>best:
                pos = (lev[-1]&-lev[-1]).bit_length()-1
                ai,bi = divmod(pos,ny)
                rows = list(xr[ai])+list(hr)
                for e in f:
                    rows[e//5] |= 1<<(5+e%5)
                for y,r in enumerate(yr[bi]):
                    for b in bits(r):
                        rows[5+b] |= 1<<(5+y)
                best, example = score, tuple(rows)
                if best==9:
                    return (best,example,None,None,None), None
    return (best,example,sum(map(len,groups.values())),compatible,tested), None

path = (3,6,12,24,16)
shapes, impossible = [],0
for g in nx.nonisomorphic_trees(10):
    c = nx.bipartite.color(g)
    x = sorted(i for i in g if not c[i])
    y = sorted(i for i in g if c[i])
    if len(x)!=5:
        continue
    d = max(dict(g.degree()).values())
    if d>4:
        impossible += 1
        continue
    if d==2:
        continue
    hr = tuple(sum(1<<x.index(i) for i in g[j]) for j in y)
    shapes.append((nx.diameter(g),hr))
shapes = [path]+[hr for diam,hr in sorted(shapes,reverse=True)]
print("forward sets",len(fs),"feasible-degree balanced tree shapes",len(shapes),
      "other balanced shapes excluded by degree >4",impossible,flush=True)
record = -1
for shape,hr in enumerate(shapes):
    res,partial = solve(hr)
    if res is None:
        print("PARTIAL shape",shape,hr,"groups/total, best, rows",partial,flush=True)
        break
    best,rr,nf,npairs,ntest = res
    w = verify(rr) if rr is not None else []
    assert rr is None or len(w)==best
    print("SHAPE",shape,"Hrows",hr,"max",best,"F_orbits",nf,
          "matrix_pairs_over_reps",npairs,"F_needing_joint_test",ntest,
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if best>record:
        record = best
        print("RECORD rows",rr,"private (tail,head,P,S)",w,flush=True)
    if best==9:
        break
```

