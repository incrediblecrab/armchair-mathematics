```python
from itertools import combinations, product
from collections import Counter
import numpy as np

# Paired-hexagon realization; vertices 12*i + 3*t + j, j in Z/3.
# t=0,1,2,3 denotes a,c,b,d.  In each column the two bidirected
# hexagons have cyclic orders a0 c0 a1 c1 a2 c2 and b0 d0 b1 d1 b2 d2.
# A matching (t,u,r,d) maps (i,t,j) to (i+d,u,j+r).
def hex_test(L):
    n = 12*L
    V = range(n)
    def v(i,t,j):
        return 12*(i%L) + 3*t + j%3
    def matching(t,u,r,d):
        return [(v(i,t,j),v(i+d,u,j+r)) for i in range(L) for j in range(3)]
    base = set()
    for i,t,j in product(range(L),(0,2),range(3)):
        for y in (v(i,t,j),v(i,t,j+1)):
            x = v(i,t+1,j)
            base.update(((x,y),(y,x)))
    nb = [[] for _ in V]
    for x,y in base:
        nb[x].append(y)

    # A labeling comprises a deletion set S and a nontrivial ordered
    # bipartition of V-S. Every surviving bidirected component must lie
    # on one side. Quotient S only by genuine column and j translations.
    maps = [[v(x//12+i,(x%12)//3,x%3+j) for x in V]
            for i,j in product(range(L),range(3))]
    reps = []
    for h in range(3):
        todo = set(combinations(V,h))
        while todo:
            S = min(todo)
            reps.append(S)
            for f in maps:
                todo.discard(tuple(sorted(f[x] for x in S)))
    LB,RB = [],[]
    for S in reps:
        cid = np.full(n,-1,dtype=np.int32)
        m = 0
        for x in V:
            if x in S or cid[x] >= 0:
                continue
            stack = [x]
            cid[x] = m
            while stack:
                for y in nb[stack.pop()]:
                    if y not in S and cid[y] < 0:
                        cid[y] = m
                        stack.append(y)
            m += 1
        z = np.arange(1,2**m-1,dtype=np.int32)
        left = ((z[None,:] >> np.maximum(cid,0)[:,None]) & 1).astype(bool)
        alive = cid[:,None] >= 0
        LB.append(left & alive)
        RB.append(~left & alive)
    def pack(blocks):
        a = np.packbits(np.concatenate(blocks,axis=1),axis=1,bitorder="little")
        return [int.from_bytes(row.tobytes(),"little") for row in a]
    K = sum(x.shape[1] for x in LB)
    ALL = (1<<K)-1
    left,right = pack(LB),pack(RB)
    del LB,RB
    cache = {}
    def masks(g):
        if g not in cache:
            arcs = matching(*g)
            if any(x == y or (x,y) in base for x,y in arcs):
                cache[g] = None
            else:
                once = seen = 0
                for x,y in arcs:
                    cross = left[x] & right[y]
                    once = (once & ~cross) | (cross & ~seen)
                    seen |= cross
                cache[g] = (ALL ^ seen,once)
        return cache[g]

    # ab crosses to the next column. With all other offsets zero, the
    # three ab arcs exiting a column are the planted three-arc cut.
    steps = sorted({1,L-1})
    shifts = [(0,)*5]
    for h in range(1,(2 if L <= 4 else 1)+1):
        for ix in combinations(range(5),h):
            for vals in product(steps,repeat=h):
                s = [0]*5
                for i,d in zip(ix,vals):
                    s[i] = d
                shifts.append(tuple(s))
    hist = [Counter(),Counter()]
    best = None
    for R,C in product((0,1),(2,3)):
        # c->R; C->b; the remaining C-side row -> remaining R-side row.
        pairs = [(0,2),(0,3),(1,3),(1,R),(C,2),(5-C,1-R)]
        for ds in shifts:
            opts = []
            for t,(pair,d) in enumerate(zip(pairs,(1,)+ds)):
                choices = []
                for r in ((0,) if t == 0 else range(3)):
                    g = (*pair,r,d)
                    val = masks(g)
                    if val is not None:
                        choices.append((g,*val))
                opts.append(choices)
            for a,b,c,e,f,g in product(*opts):
                light = e[1] & f[1] & g[1]
                ab0,ad0,cd0 = a[1],b[1],c[1]
                intact = not (light & ab0 & ad0 & cd0)
                hit = (bool(light & a[2] & ad0 & cd0),
                       bool(light & ab0 & b[2] & cd0),
                       bool(light & ab0 & ad0 & c[2]))
                hist[any(ds)][intact,hit] += 1
                score = 3*sum(hit)
                if intact and (best is None or score > best[0]):
                    best = (score,tuple(q[0] for q in (a,b,c,e,f,g)),hit)
                if intact and score == 9:
                    E = base.union(*(matching(*q[0]) for q in (a,b,c,e,f,g)))
                    out = [{y for u,y in E if x == u} for x in V]
                    inc = [{u for u,y in E if x == y} for x in V]
                    def reach(A,x,S,ban=None):
                        seen,stack = {x},[x]
                        while stack:
                            u = stack.pop()
                            for y in A[u]:
                                if y not in S and y not in seen and (u,y) != ban:
                                    seen.add(y)
                                    stack.append(y)
                        return seen
                    SS = [S for k in range(3) for S in combinations(V,k)]
                    for S in SS:
                        x = next(u for u in V if u not in S)
                        assert len(reach(out,x,S)) == len(reach(inc,x,S)) == n-len(S)
                    W = {(x,y):next(S for S in SS if x not in S and y not in S
                                     and y not in reach(out,x,S,(x,y))) for x,y in E}
                    deg = Counter((len(inc[x]),len(out[x])) for x in V)
                    assert (3,3) not in deg and len(E) == 42*L
                    print("VERIFIED",L,best,"degrees",deg,"intact checks",len(SS),
                          "witnesses",sorted(W.items()),flush=True)
                    return True
    print("L",L,"S orbits",len(reps),"cut labelings",K,"best intact",best,flush=True)
    for name,histogram in zip(("planted","shifted"),hist):
        print(name,"total",sum(histogram.values()),"intact",sum(
              c for (ok,_),c in histogram.items() if ok),
              "(intact,ab/ad/cd separator flags):counts",
              sorted((int(ok),''.join(str(int(x)) for x in hit),c)
                     for (ok,hit),c in histogram.items()),flush=True)
    return False

for L in (2,3,4,5,6):
    if hex_test(L):
        break
```
