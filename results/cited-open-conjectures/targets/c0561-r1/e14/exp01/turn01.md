```python
import itertools, math, time
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def submasks(x):
    a = [0]
    for i in bits(x):
        a += [v | (1 << i) for v in a]
    return np.array(a, dtype=np.int32)

class GraphSearch:
    def __init__(self, k, d):
        self.k, self.d = k, d
        edges = list(itertools.combinations(range(k), 2))
        n = self.n = len(edges)
        self.target = math.comb(n, d) + 1
        ebit = {e: 1 << i for i, e in enumerate(edges)}
        maps = np.array([[ebit[tuple(sorted((p[i], p[j])))] for i,j in edges]
                         for p in itertools.permutations(range(k))], dtype=np.int32).T
        tabs = []
        for off in range(0, n, 7):
            tab = np.zeros((1 << min(7, n-off), maps.shape[1]), dtype=np.int32)
            for x in range(1, len(tab)):
                b = x & -x
                tab[x] = tab[x ^ b] | maps[off + b.bit_length() - 1]
            tabs.append(tab)
        self.rep, weights = [], []
        ids = self.ids = np.full(1 << n, -1, np.int16)
        for mask in range(1 << n):
            if ids[mask] >= 0:
                continue
            images = tabs[0][mask & 127].copy()
            for j in range(1, len(tabs)):
                images |= tabs[j][(mask >> (7*j)) & 127]
            orb = np.unique(images)
            assert orb[0] == mask
            ids[orb] = len(self.rep)
            self.rep.append(mask)
            weights.append(len(orb))
        self.w = np.array(weights, dtype=np.int32)
        m = self.m = len(weights)
        self.all = (1 << m) - 1
        assert sum(weights) == 1 << n
        self.S = [s for s in self.rep if s.bit_count() == d+1]
        self.center = sum(1 << i for i,s in enumerate(self.rep)
                          if d < s.bit_count() < n-d)
        # R_i -> L_i lets paths traverse deleted intermediate classes.
        src, sink = 2*m, 2*m+1
        arcs = [(src,i,1) for i in range(m)] + [(m+i,sink,1) for i in range(m)]
        inf = (1 << n) + 1
        for i,s in enumerate(self.rep):
            arcs.append((m+i,i,inf))
            for j in {int(ids[s ^ (1 << e)]) for e in bits(s)}:
                arcs.append((j,m+i,inf))
        rr,cc,vv = zip(*arcs)
        self.net = csr_matrix((np.array(vv, np.int32),(rr,cc)),shape=(sink+1,sink+1))
        self.net.sort_indices()
        self.lpos = np.arange(self.net.indptr[src], self.net.indptr[src+1])
        self.rpos = np.array([self.net.indptr[m+i+1]-1 for i in range(m)])
        assert np.all(self.net.indices[self.rpos] == sink)
        self.rows = {}

    def width(self, H, extract=False):
        m = self.m
        flags = np.unpackbits(np.frombuffer(H.to_bytes((m+7)//8,'little'),np.uint8),
                              bitorder='little')[:m]
        w = flags*self.w
        g = self.net
        g.data[self.lpos] = g.data[self.rpos] = w
        f = maximum_flow(g,2*m,2*m+1,method='dinic')
        width = int(w.sum())-int(f.flow_value)
        if not extract:
            return width
        res = g-f.flow
        res.eliminate_zeros()
        ix = breadth_first_order(res,2*m,directed=True,return_predecessors=False)
        z = np.zeros(2*m+2,bool)
        z[ix] = True
        a = z[:m] & ~z[m:2*m] & (flags != 0)
        assert int(self.w[a].sum()) == width
        return width,int.from_bytes(np.packbits(a,bitorder='little').tobytes(),'little')

    def row(self,s):
        if s not in self.rows:
            outside = submasks(((1 << self.n)-1)^s)
            found = {}
            v = np.zeros(self.m,np.uint8)
            for t in submasks(s):
                v.fill(0)
                v[self.ids[outside | t]] = 1
                D = int.from_bytes(np.packbits(v,bitorder='little').tobytes(),'little')
                found.setdefault(D,int(t))
            self.rows[s] = found
        return self.rows[s]

    def preprocess(self):
        self.allowed = {}
        cache = {}
        for s in self.S:
            row = self.row(s)
            ok = []
            for D in sorted(row,key=int.bit_count):
                if any(D & E == E for E in ok):
                    continue
                if D not in cache:
                    cache[D] = self.width(self.all ^ D)
                if cache[D] >= self.target:
                    ok.append(D)
            self.allowed[s] = ok
        print("root trace options after dominance and exact width pruning:",
              sorted(Counter(map(len,self.allowed.values())).items()),
              "width calls",len(cache),flush=True)

    def run(self, seconds):
        start = time.monotonic()
        closed = set()
        todo = [(self.all,0)]
        stats = Counter()
        while todo and time.monotonic()-start < seconds:
            H,depth = todo.pop()
            if H in closed:
                stats['duplicate'] += 1
                continue
            closed.add(H)
            stats['max_depth'] = max(stats['max_depth'],depth)
            w,A = self.width(H, True)
            if w < self.target:
                stats['width_prune'] += 1
                continue
            best,choice = None,None
            for s,opts in self.allowed.items():
                # Even a trace discarded at preprocessing can protect A only if
                # A also avoids a retained option: A already exceeds the cutoff.
                if any(not (D&A) for D in opts):
                    continue
                ds = sorted(set(D&H for D in opts),key=int.bit_count)
                minimal = []
                for D in ds:
                    if not any((D&E)==E for E in minimal):
                        minimal.append(D)
                score = (len(minimal),-min(((D&A).bit_count() for D in minimal),default=0),
                         -sum((D&A).bit_count() for D in minimal))
                if best is None or score < best:
                    best,choice = score,minimal
                if not minimal:
                    break
            if choice is None:
                cert = [(s,next(t for D,t in self.row(s).items() if not (D&A)))
                        for s in self.S]
                selected = [self.rep[i] for i in bits(A)]
                # Independent containment check using all labeled submasks.
                for i in bits(A):
                    assert all(not ((A >> int(self.ids[u])) & 1)
                               for u in submasks(self.rep[i]) if u != self.rep[i])
                print("HIT",self.k,w,selected,"missing traces",cert,flush=True)
                return
            stats['branch'] += 1
            todo.extend((H^D,depth+1) for D in choice)
        print("K",self.k,"EXHAUSTED" if not todo else "PARTIAL",
              "pending",len(todo),"unique nodes",len(closed),dict(stats),
              "search seconds",round(time.monotonic()-start,2),flush=True)
        self.pending,self.visited = todo,closed

g6 = GraphSearch(6,6)
print("K6 classes",g6.m,"seven-edge types",len(g6.S),
      "root width",g6.width(g6.all),"threshold",g6.target,flush=True)
g6.preprocess()
g6.run(220)
```
