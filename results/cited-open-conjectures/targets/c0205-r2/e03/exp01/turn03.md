```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
import networkx as nx
import numpy as np
from pysat.solvers import Solver

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

@lru_cache(None)
def xperms(x):
    return [(p, tuple(sum(1 << p[i] for i in bits(m)) for m in range(1 << x)))
            for p in permutations(range(x))]

@lru_cache(None)
def trees(n):
    gs = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    out = []
    for g in gs:
        c = nx.bipartite.color(g)
        for side in (0, 1):
            X = [v for v in g if c[v] == side]
            Y = [v for v in g if c[v] != side]
            out.append((len(X), tuple(sum(1 << X.index(v) for v in g[u]) for u in Y)))
    return out

def forests(x,y,h):
    n = x+y
    candidates = []
    if h == n-1:
        candidates = trees(n)
    else:
        assert h == n-2
        for a in range(1,n//2+1):
            for (s,U),(t,V) in product(trees(a),trees(n-a)):
                if s+t == x:
                    candidates.append((x,U+tuple(v << s for v in V)))
    ret = set()
    for s,U in candidates:
        if s != x or len(U) != y:
            continue
        reachable = {0}
        for v in U:
            reachable |= {m | (1 << i) for m in reachable for i in bits(v & ~m)}
        if any(m.bit_count() >= 3 for m in reachable):
            ret.add(min(tuple(sorted(tr[v] for v in U)) for _,tr in xperms(x)))
    return sorted(ret)

def symmetries(x,y,H):
    ident = tuple(range(x))
    for j in range(1,y):
        if H[j] == H[j-1]:
            q = list(range(y))
            q[j],q[j-1] = q[j-1],q[j]
            yield ident,tuple(q)
    for p,tr in xperms(x):
        if p == ident or tuple(sorted(tr[v] for v in H)) != H:
            continue
        slots = defaultdict(list)
        for j in reversed(range(y)):
            slots[H[j]].append(j)
        yield p,tuple(slots[tr[v]].pop() for v in H)

def representatives(good,x,y,H):
    remaining = set(good)
    maps = [[1 << (i*y+j) for i in p for j in q] for p,q in symmetries(x,y,H)]
    while remaining:
        F = remaining.pop()
        yield F
        todo = [F]
        while todo:
            inds = list(bits(todo.pop()))
            for tr in maps:
                f = sum(tr[i] for i in inds)
                assert f in good
                if f in remaining:
                    remaining.remove(f)
                    todo.append(f)

def minimal(masks):
    out = []
    for m in sorted(set(map(int,masks)),key=int.bit_count):
        if not any((t & m) == t for t in out):
            out.append(m)
    return out

def degree(g,r,exact):
    if r > len(g) or (exact and r < 0):
        yield []
        return
    if r > 0:
        yield from combinations(g,len(g)-r+1)
    if exact:
        for t in combinations(g,r+1):
            yield [-v for v in t]

class Cuts:
    def __init__(self,x,y):
        self.x,self.y = x,y
        n = x+y
        self.arcs = [(u,v) for u in range(n) for v in range(n)
                     if u != v and (u < x) == (v < x)]
        self.groups = [[i+1 for i,(u,v) in enumerate(self.arcs) if u == t]
                       for t in range(n)] + [
                       [i+1 for i,(u,v) in enumerate(self.arcs) if v == t]
                       for t in range(n)]
        groups = [sum(1 << (v-1) for v in g) for g in self.groups]
        xx = (1 << x)-1
        rect = [[sum(1 << (i*y+j) for i in bits(a) for j in bits(b))
                 for b in range(1 << y)] for a in range(1 << x)]
        self.rect = rect
        self.parts = []
        fc,hc,aa,bb,ban,cap = [],[],[],[],[],[]
        full = (1 << n)-1
        for s,t in combinations(range(n),2):
            alive = full ^ (1 << s) ^ (1 << t)
            A = (alive-1) & alive
            while A:
                B = alive ^ A
                ax,bx,ay,by = A & xx,B & xx,A >> x,B >> x
                fc.append(rect[ax][by])
                hc.append(rect[bx][ay])
                aa.append(rect[ax][ay])
                bb.append(rect[bx][by])
                k = sum(1 << i for i,(u,v) in enumerate(self.arcs)
                        if (A >> u) & 1 and (B >> v) & 1)
                ban.append(k)
                cap.append([(g & ~k).bit_count() for g in groups])
                if ay and bx and A.bit_count() >= 2 and B.bit_count() >= 2:
                    self.parts.append((ax,ay,bx,by))
                A = (A-1) & alive
        assert len(fc) == 28050
        self.fc,self.hc,self.ban = [np.array(v,dtype=np.uint64) for v in (fc,hc,ban)]
        self.cap = np.ascontiguousarray(np.array(cap,dtype=np.int8).T)

    def solve(self,H,F):
        x,y = self.x,self.y
        hm = sum(1 << (i*y+j) for j,m in enumerate(H) for i in bits(m))
        fx,fy = [0]*x,[0]*y
        for e in bits(F):
            i,j = divmod(e,y)
            fx[i] += 1
            fy[j] += 1
        dx = [sum((m >> i) & 1 for m in H) for i in range(x)]
        dy = [m.bit_count() for m in H]
        lower = ([3-t for t in fx] + [max(0,4-t) for t in dy] +
                 [max(0,4-t) for t in dx] + [3-t for t in fy])
        exact = [True]*x + [False]*y + [False]*x + [True]*y
        clauses = [list(c) for g,r,b in zip(self.groups,lower,exact) for c in degree(g,r,b)]
        cross = self.hc & np.uint64(hm)
        no_f = (self.fc & np.uint64(F)) == 0
        possible = no_f & (cross != 0) & ((cross & (cross-np.uint64(1))) == 0)
        for caps,r in zip(self.cap,lower):
            possible &= caps >= r
        cross1,ban1 = cross[possible],self.ban[possible]
        selectors = {}
        for e in bits(hm):
            bans = minimal(ban1[cross1 == np.uint64(1 << e)])
            if bans == [0]:
                continue
            choices = []
            for b in bans:
                if b.bit_count() == 1:
                    choices.append(-b.bit_length())
                else:
                    if b not in selectors:
                        w = len(self.arcs)+len(selectors)+1
                        selectors[b] = w
                        clauses.extend([[-w,-(i+1)] for i in bits(b)])
                    choices.append(selectors[b])
            clauses.append(choices)
        rounds = 0
        with Solver(name='g4',bootstrap_with=clauses) as sat:
            while sat.solve():
                model = sum(1 << (v-1) for v in sat.get_model() if 0 < v <= len(self.arcs))
                if not rounds:
                    need = np.unique(self.ban[no_f & (cross == 0)])
                violated = need[(need & np.uint64(model)) == 0]
                if not len(violated):
                    E = [self.arcs[i] for i in bits(model)]
                    E += [(i,x+j) for i,j in (divmod(e,y) for e in bits(F))]
                    E += [(x+j,i) for i,j in (divmod(e,y) for e in bits(hm))]
                    return rounds,sorted(E)
                for b in minimal(violated):
                    sat.add_clause([i+1 for i in bits(b)])
                rounds += 1
        return rounds,None

class Screen:
    def __init__(self,C,l):
        x,y = C.x,C.y
        self.x,self.y = x,y
        fs = [(sum(1 << i for i in f),f) for f in combinations(range(x*y),l)
              if any(len({i//y for i in t}) == len({i%y for i in t}) == 3
                     for t in combinations(f,3))]
        self.masks = [m for m,f in fs]
        fm = np.array(self.masks,dtype=np.uint64)
        fe = np.array([f for m,f in fs],dtype=np.int16)
        self.allF = (1 << len(fs))-1
        def pack(a):
            return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
        hit = [pack((fm & np.uint64(1 << i)) != 0) for i in range(x*y)]
        @lru_cache(None)
        def touch(a,b):
            if not (a and b):
                return 0
            if a & (a-1):
                return touch(a & -a,b) | touch(a & (a-1),b)
            if b & (b-1):
                return touch(a,b & -b) | touch(a,b & (b-1))
            return hit[(a.bit_length()-1)*y+b.bit_length()-1]
        @lru_cache(None)
        def quota(isX,sub,r):
            if r <= 0 or not sub:
                return self.allF
            if r > l-2:
                return 0
            if sub & (sub-1):
                return quota(isX,sub & -sub,r) & quota(isX,sub & (sub-1),r)
            coords = fe//y if isX else fe%y
            return pack(np.sum(coords == sub.bit_length()-1,axis=1) >= r)
        self.cuts = []
        for ax,ay,bx,by in C.parts:
            ok = self.allF ^ touch(ax,by)
            ok &= quota(True,ax,4-x+bx.bit_count())
            ok &= quota(False,by,4-y+ay.bit_count())
            if ax:
                ok &= touch(ax,ay)
            if by:
                ok &= touch(bx,by)
            if ok:
                self.cuts.append((ay,bx,5-y+by.bit_count(),5-x+ax.bit_count(),
                                  C.rect[bx][ay],ok))

    def passing(self,H):
        x,y = self.x,self.y
        hm = sum(1 << (i*y+j) for j,m in enumerate(H) for i in bits(m))
        dx = [sum((v >> i) & 1 for v in H) for i in range(x)]
        dy = [v.bit_count() for v in H]
        mx = [min((dx[i] for i in bits(a)),default=99) for a in range(1 << x)]
        my = [min((dy[i] for i in bits(a)),default=99) for a in range(1 << y)]
        seen = {1 << i:0 for i in bits(hm)}
        for ay,bx,ry,rx,c,ok in self.cuts:
            e = hm & c
            if e and not e & (e-1) and my[ay] >= ry and mx[bx] >= rx:
                seen[e] |= ok
        good = self.allF
        for z in seen.values():
            good &= z
        return {self.masks[i] for i in bits(good)}

def verify(x,y,E):
    n = x+y
    G = nx.DiGraph()
    G.add_nodes_from(range(n))
    G.add_edges_from(E)
    assert len(set(E)) == len(E) == G.number_of_edges() and not list(nx.selfloop_edges(G))
    deg = [(G.in_degree(i),G.out_degree(i)) for i in range(n)]
    assert all(a >= 4 and b == 3 for a,b in deg[:x])
    assert all(a == 3 and b >= 4 for a,b in deg[x:])
    sets = [s for k in range(3) for s in combinations(range(n),k)]
    def remaining(g,s):
        return g.subgraph(set(range(n)).difference(s))
    assert all(nx.is_strongly_connected(remaining(G,s)) for s in sets)
    witnesses = []
    for u,v in E:
        G.remove_edge(u,v)
        s = next(s for s in sets if u not in s and v not in s
                 and not nx.has_path(remaining(G,s),u,v))
        witnesses.append((u,v,s))
        G.add_edge(u,v)
    return dict(edges=E,indegree_outdegree=deg,strong_deletion_sets=len(sets),
                arc_deletion_witnesses=witnesses)

def run():
    for x,y,cases in [(4,7,[(3,10,139)]),(5,6,[(3,9,0),(3,10,0),(4,10,1921)])]:
        C = Cuts(x,y)
        prev = None
        for l,h,expected in cases:
            if l != prev:
                z = Screen(C,l)
                prev = l
            counts = Counter()
            Hs = forests(x,y,h)
            nrep = raw = 0
            for H in Hs:
                good = z.passing(H)
                raw += len(good)
                for F in representatives(good,x,y,H):
                    nrep += 1
                    rounds,E = C.solve(H,F)
                    if E is not None:
                        print("VERIFIED HIT",(x,y,l,h),verify(x,y,E),flush=True)
                        return
                    counts[rounds] += 1
            assert nrep == expected
            print((x,y,l,h),"H classes",len(Hs),"passing placements",raw,
                  "passing pair classes",nrep,"UNSAT counts by connectivity-cut rounds",
                  dict(sorted(counts.items())),"SAT 0",flush=True)
run()
```
