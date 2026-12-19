```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="digraph3_"))
src = r'''
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import defaultdict
from pathlib import Path
import pickle, time
import numpy as np
import networkx as nx
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

@lru_cache(None)
def xp(x):
    return [(p, tuple(sum(1 << p[i] for i in bits(m)) for m in range(1 << x)))
            for p in permutations(range(x))]

@lru_cache(None)
def trees(n):
    gs = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    out = []
    for g in gs:
        color = nx.bipartite.color(g)
        for side in (0,1):
            X = [v for v in g if color[v] == side]
            Y = [v for v in g if color[v] != side]
            out.append((len(X), tuple(sum(1 << X.index(v) for v in g[u]) for u in Y)))
    return out

@lru_cache(None)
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
        match = {0}
        for v in U:
            match |= {m | (1 << i) for m in match for i in bits(v & ~m)}
        if not any(m.bit_count() >= 3 for m in match):
            continue
        ret.add(min(tuple(sorted(tr[v] for v in U)) for _,tr in xp(x)))
    return sorted(ret)

def generators(x,y,H):
    ident = tuple(range(x))
    for j in range(1,y):
        if H[j] == H[j-1]:
            q = list(range(y))
            q[j],q[j-1] = q[j-1],q[j]
            yield ident,tuple(q)
    subgroup = {ident}
    gen = []
    for p,tr in xp(x):
        if p in subgroup or tuple(sorted(tr[v] for v in H)) != H:
            continue
        slots = defaultdict(list)
        for j in reversed(range(y)):
            slots[H[j]].append(j)
        yield p,tuple(slots[tr[v]].pop() for v in H)
        gen.append(p)
        stack = list(subgroup)
        while stack:
            a = stack.pop()
            for b in gen:
                c = tuple(a[t] for t in b)
                if c not in subgroup:
                    subgroup.add(c)
                    stack.append(c)

class Search:
    def __init__(self,x,y,l):
        self.x,self.y,self.l = x,y,l
        self.xx,self.yy = (1<<x)-1,(1<<y)-1
        fs = []
        for f in combinations(range(x*y),l):
            if any(len({i//y for i in t}) == len({i%y for i in t}) == 3
                   for t in combinations(f,3)):
                fs.append((sum(1<<i for i in f), f))
        fs.sort()
        self.fm = np.array([m for m,f in fs],dtype=np.uint64)
        self.fe = np.array([f for m,f in fs],dtype=np.int16)
        self.M = len(fs)
        self.allF = (1<<self.M)-1
        self.iota = np.arange(self.M,dtype=np.int32)
        self.powers = np.array([1<<i for i in range(x*y)],dtype=np.uint64)
        def pack(a):
            return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
        hit = [pack((self.fm & v)!=0) for v in self.powers]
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
        def quota(isX,sub,need):
            if need <= 0 or not sub:
                return self.allF
            if need > l-2:
                return 0
            if sub & (sub-1):
                return quota(isX,sub & -sub,need) & quota(isX,sub & (sub-1),need)
            i = sub.bit_length()-1
            coords = self.fe//y if isX else self.fe%y
            return pack(np.sum(coords==i,axis=1)>=need)
        self.rect = [[sum(1<<(i*y+j) for i in bits(a) for j in bits(b))
                      for b in range(1<<y)] for a in range(1<<x)]
        self.cuts = []
        full = (1<<(x+y))-1
        tot = 0
        for s,t in combinations(range(x+y),2):
            alive = full ^ (1<<s) ^ (1<<t)
            A = (alive-1)&alive
            while A:
                B = alive^A
                ax,bx,ay,by = A&self.xx,B&self.xx,A>>x,B>>x
                tot += 1
                if ay and bx and A.bit_count()>=2 and B.bit_count()>=2:
                    ok = self.allF ^ touch(ax,by)
                    ok &= quota(True,ax,4-x+bx.bit_count())
                    ok &= quota(False,by,4-y+ay.bit_count())
                    # In D-S, A must reach the heavy tail inside A, and
                    # the heavy head must reach all of B inside B.
                    if ax:
                        ok &= touch(ax,ay)
                    if by:
                        ok &= touch(bx,by)
                    if ok:
                        self.cuts.append((ax,ay,bx,by,5-y+by.bit_count(),
                                          5-x+ax.bit_count(),self.rect[bx][ay],ok))
                A = (A-1)&alive
        assert tot == 28050
        self.permcache = {}

    def orbits(self,H):
        ii = self.iota
        maps = []
        for p,q in generators(self.x,self.y,H):
            key = p,q
            if key not in self.permcache:
                if len(self.permcache)>96:
                    self.permcache.clear()
                perm = [i*self.y+j for i in p for j in q]
                v = np.bitwise_or.reduce(self.powers[perm][self.fe],axis=1)
                ix = np.searchsorted(self.fm,v).astype(np.int32)
                assert np.array_equal(self.fm[ix],v)
                self.permcache[key] = ix
            maps.append(self.permcache[key])
        if not maps:
            return self.M,ii
        a,b = np.tile(ii,len(maps)),np.concatenate(maps)
        g = coo_matrix((np.ones(len(a),dtype=np.int8),(a,b)),shape=(self.M,self.M))
        return connected_components(g,directed=False)

    def screen(self,H):
        x,y = self.x,self.y
        hm = sum(1<<(i*y+j) for j,v in enumerate(H) for i in bits(v))
        dx = [sum((v>>i)&1 for v in H) for i in range(x)]
        dy = [v.bit_count() for v in H]
        mx = [min((dx[i] for i in bits(a)),default=99) for a in range(1<<x)]
        my = [min((dy[i] for i in bits(a)),default=99) for a in range(1<<y)]
        seen = {1<<i:0 for i in bits(hm)}
        for ax,ay,bx,by,ry,rx,c,ok in self.cuts:
            e = hm & c
            if e and not e & (e-1) and my[ay]>=ry and mx[bx]>=rx:
                seen[e] |= ok
        good = self.allF
        for z in seen.values():
            good &= z
        return good

def run(root):
    for x,y,l,hs in [(4,7,3,[10]),(5,6,3,[9,10]),(5,6,4,[10])]:
        z = Search(x,y,l)
        for h in hs:
            start = time.monotonic()
            HH = forests(x,y,h)
            total = raw = 0
            reps = []
            for H in HH:
                nc,lab = z.orbits(H)
                total += nc
                good = z.screen(H)
                raw += good.bit_count()
                if good:
                    ix = np.flatnonzero(np.unpackbits(
                        np.frombuffer(good.to_bytes((z.M+7)//8,"little"),dtype=np.uint8),
                        bitorder="little",count=z.M))
                    labels,first = np.unique(lab[ix],return_index=True)
                    assert np.count_nonzero(np.isin(lab,labels)) == len(ix)
                    reps.extend((H,int(z.fm[i])) for i in ix[first])
            key = (x,y,l,h)
            with (root/("case_%d_%d_%d_%d.pkl"%key)).open("wb") as f:
                pickle.dump(reps,f)
            print(key,"H classes",len(HH),"F placements/H",z.M,
                  "pair classes",total,"pass cut screen",len(reps),
                  "passing placements",raw,"seconds",round(time.monotonic()-start,2),flush=True)
'''
(work/"stage.py").write_text(src)
print("work:",work,flush=True)
exec(compile(src,str(work/"stage.py"),"exec"))
run(work)
```
