```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial
from time import monotonic
import hashlib
import networkx as nx
from pysat.solvers import Minisat22

start = monotonic()
deadline = start + 265
pc = int.bit_count
bits = [[i for i in range(6) if m >> i & 1] for m in range(64)]
masks = range(64)

@lru_cache(None)
def relabelings(n):
    return [tuple(sum(1 << p[i] for i in range(n) if m >> i & 1)
                  for m in range(1 << n)) for p in permutations(range(n))]

def component(rows, ncols):
    return ncols, min(tuple(sorted(p[r] for r in rows)) for p in relabelings(ncols))

def enumerate_forests():
    types = {1: [(0, (0,)), (1, ())]}
    for n in range(2, 11):
        found = set()
        for t in nx.nonisomorphic_trees(n):
            col = nx.bipartite.color(t)
            for s in (0, 1):
                a = [v for v in t if col[v] == s]
                b = [v for v in t if col[v] != s]
                if max(len(a), len(b)) <= 6:
                    found.add(component([sum(1 << j for j, v in enumerate(b)
                                             if t.has_edge(u, v)) for u in a], len(b)))
        types[n] = sorted(found)
    out = []
    for i in range(1, 5):
        for j in range(i, (12-i)//2 + 1):
            k = 12-i-j
            for a in types[i]:
                for b in types[j]:
                    if i == j and a > b:
                        continue
                    for c in types[k]:
                        if j == k and b > c:
                            continue
                        if a[0]+b[0]+c[0] == 6:
                            h = a[1] + tuple(r << a[0] for r in b[1]) + tuple(
                                r << (a[0]+b[0]) for r in c[1])
                            assert len(h) == 6 and sum(map(pc, h)) == 9
                            out.append(h)
    assert len(set(out)) == len(out)
    return sorted(out)

forests = enumerate_forests()

def tree_count(a, b):
    if not a or not b:
        return int(a+b == 1)
    return a**(b-1) * b**(a-1)

labelled = 0
for a in range(7):
    for b in range(7):
        for c in range(7-a):
            for d in range(7-b):
                labelled += (comb(6,a)*comb(6,b)*comb(6-a,c)*comb(6-b,d)
                             *tree_count(a,b)*tree_count(c,d)*tree_count(6-a-c,6-b-d))
assert labelled % 6 == 0
labelled //= 6
orbit_total = 0
for h in forests:
    sh = tuple(sorted(h))
    aut = sum(tuple(sorted(p[r] for r in h)) == sh for p in relabelings(6))
    for f in Counter(h).values():
        aut *= factorial(f)
    orbit_total += factorial(6)**2 // aut
assert orbit_total == labelled
print("Forest classes, independently checked labelled total, class-list SHA256:",
      len(forests), labelled, hashlib.sha256(bytes(x for h in forests for x in h)).hexdigest(),
      flush=True)

@lru_cache(None)
def local_ok(marked, unmarked, inside, outside):
    # Can the prescribed margins avoid U x J? Check all row-subset flow cuts.
    # A perfect matching additionally requires |U|+|J| <= 6.
    if marked + unmarked + len(inside) > 6:
        return False
    for a in range(marked+unmarked+1):
        for b in range(7-marked-unmarked):
            demand = 4*(a+b) - max(0,a-unmarked) - max(0,b-(3-unmarked))
            capacity = sum(min(b,d) for d in inside) + sum(min(a+b,d) for d in outside)
            if demand > capacity:
                return False
    return True

@lru_cache(maxsize=256)
def allowed(deg):
    out = []
    for j in masks:
        inside = tuple(sorted(deg[c] for c in bits[j]))
        outside = tuple(sorted(deg[c] for c in bits[63^j]))
        g = [[] for _ in range(7)]
        for u in masks:
            if local_ok(pc(u&7), pc(u&56), inside, outside):
                g[pc(u)].append(u)
        out.append(g)
    return out

def transpose(h):
    return tuple(sum(1 << i for i in range(6) if h[i] >> j & 1) for j in range(6))

def options(h, ht, dp, dq):
    p, q = allowed(dp), allowed(dq)
    edges = {(i,j): set() for i in range(6) for j in bits[h[i]]}
    for i in range(1,64):
        once = twice = 0
        for r in bits[i]:
            twice |= once & h[r]
            once |= h[r]
        for j in range(1,64):
            hit = once & j
            if pc(hit) != 1 or twice & j:
                continue
            c = hit.bit_length()-1
            r = (ht[c]&i).bit_length()-1
            target = 10-pc(i)-pc(j)
            dest = edges[r,c]
            for a in range(max(0,target-6), min(6,target)+1):
                for u in p[j][a]:
                    for w in q[i][target-a]:
                        if not (u&w&7):
                            dest.add(((u,j) if u else (0,0), (w,i) if w else (0,0)))
    return edges

class Encoding:
    def __init__(self):
        self.n = 0
        self.cl = []
        self.true = self.var()
        self.cl.append([self.true])
    def var(self):
        self.n += 1
        return self.n
    def exact(self, xs, n):
        self.cl.extend([-x for x in t] for t in combinations(xs,n+1))
        self.cl.extend(list(t) for t in combinations(xs,len(xs)-n+1))
    def block(self, degrees, sort_marked):
        m = [[self.var() for _ in range(6)] for _ in range(6)]
        for i in range(6):
            self.exact(m[i], 3 if i < 3 else 4)
            self.exact([m[j][i] for j in range(6)], degrees[i])
        match = [[self.var() for _ in range(6)] for _ in range(6)]
        for i in range(6):
            self.cl.append(match[i])
            self.cl.extend([ -match[a][i], -match[b][i]] for a,b in combinations(range(6),2))
            self.cl.extend([-match[i][j], m[i][j]] for j in range(6))
        # Unmarked rows can be sorted independently in P and Q^T. The three
        # marked labels may be permuted simultaneously, so sort those in P only.
        for i in ([0,1,3,4] if sort_marked else [3,4]):
            eq = self.true
            for c in reversed(range(6)):
                a, b = m[i][c], m[i+1][c]
                self.cl.append([-eq,a,-b])
                nxt = self.var()
                self.cl.extend(([-eq,a,b,nxt],[-eq,-a,-b,nxt]))
                eq = nxt
        return m
    def zero_var(self, block, cache, key):
        if key not in cache:
            u,j = key
            vs = [block[r][c] for r in bits[u] for c in bits[j]]
            if not vs:
                cache[key] = self.true
            elif len(vs) == 1:
                cache[key] = -vs[0]
            else:
                z = cache[key] = self.var()
                self.cl.extend([-z,-v] for v in vs)
                self.cl.append([z]+vs)
        return cache[key]
    def witnesses(self, edges, p, q):
        cp, cq = {}, {}
        for opts in edges.values():
            if ((0,0),(0,0)) in opts:
                continue
            pairs = [(self.zero_var(p,cp,a),self.zero_var(q,cq,b)) for a,b in sorted(opts)]
            if len({a for a,b in pairs}) > len({b for a,b in pairs}):
                pairs = [(b,a) for a,b in pairs]
            groups = defaultdict(list)
            for a,b in pairs:
                groups[a].append(b)
            terms = []
            for a,bs in groups.items():
                if self.true in bs:
                    terms.append(a)
                elif a == self.true:
                    terms.extend(bs)
                else:
                    t = self.var()
                    terms.append(t)
                    self.cl.extend(([-t,a],[-t]+bs))
            self.cl.append(terms)

def bad_rectangles(mat, entry):
    union = [0]*4096
    new = set()
    for a in range(1,4096):
        lb = a & -a
        union[a] = union[a^lb] | mat[lb.bit_length()-1]
        n = 10-pc(a)
        missing = 4095^union[a]
        if 1 <= n <= pc(missing):
            rr = [r for r in range(12) if a >> r & 1]
            for cc in combinations([c for c in range(12) if missing >> c & 1], n):
                new.add(tuple(sorted(entry[r][c] for r in rr for c in cc if entry[r][c])))
    return new

def certificate(mat):
    def matching(off):
        return next(t for t in permutations(range(off,off+6))
                    if all(mat[off+i] >> c & 1 for i,c in enumerate(t)))
    diag = matching(0)+matching(6)
    arcs = [(r,v) for r in range(12) for v in range(12) if r != v and mat[r] >> diag[v] & 1]
    d = nx.DiGraph()
    d.add_nodes_from(range(12))
    d.add_edges_from(arcs)
    deg = [(d.in_degree(v),d.out_degree(v)) for v in d]
    assert deg == [(4,3)]*6+[(3,4)]*6 and len(arcs) == 42
    sets = [s for z in range(3) for s in combinations(range(12),z)]
    checks = []
    for s in sets:
        rem = d.subgraph(set(d)-set(s))
        root = min(rem)
        fw = 1+len(nx.descendants(rem,root))
        bw = 1+len(nx.ancestors(rem,root))
        assert fw == bw == len(rem)
        checks.append((s,root,fw,bw))
    sep = []
    for u,v in arcs:
        d.remove_edge(u,v)
        s = next(s for s in sets if u not in s and v not in s and not nx.has_path(
            d.subgraph(set(d)-set(s)), u,v))
        sep.append((u,v,s))
        d.add_edge(u,v)
    print("CANDIDATE. Augmented row masks:", mat, "diagonal columns:", diag)
    print("Arcs:", arcs, "degrees (in,out):", deg)
    print("Deletion checks (S,root,forward count,reverse count):", checks)
    print("Separators (tail,head,S):", sep, flush=True)

stats = Counter()
lazy = Counter()
unknown = []
def search(h):
    ht = transpose(h)
    dp = tuple(5-pc(x) for x in ht)
    dq = tuple(5-pc(x) for x in h)
    if min(dp+dq) <= 0:
        return "internal matching impossible by degree"
    # A cover of H of size <=2 separates surviving Y from surviving X.
    for i in range(1,64):
        nh = 0
        for r in bits[i]:
            nh |= h[r]
        if 6-pc(i)+pc(nh) <= 2:
            return "heavy cover of size <=2"
    edges = options(h,ht,dp,dq)
    if not all(edges.values()):
        return "missing individual witness by local screen"
    enc = Encoding()
    p, q = enc.block(dp,True), enc.block(dq,False)
    enc.witnesses(edges,p,q)
    entry = [[0]*12 for _ in range(12)]
    fixed = [1 << (6+r) if r < 3 else 0 for r in range(6)] + list(h)
    for r in range(6):
        for c in range(6):
            entry[r][c] = p[r][c]
            entry[6+r][6+c] = q[c][r]
    rounds = 0
    with Minisat22(bootstrap_with=enc.cl) as solver:
        while monotonic() < deadline:
            solver.conf_budget(18000)
            sat = solver.solve_limited()
            if sat is None:
                return "conflict budget"
            if not sat:
                lazy[rounds] += 1
                return "joint UNSAT after cuts" if rounds else "joint UNSAT before cuts"
            pos = {v for v in solver.get_model() if v > 0}
            mat = [fixed[r] | sum(1 << c for c in range(12) if entry[r][c] in pos)
                   for r in range(12)]
            new = bad_rectangles(mat,entry)
            if not new:
                certificate(mat)
                return "certified counterexample"
            for cl in sorted(new):
                solver.add_clause(list(cl))
            rounds += 1
    return "time budget"

for idx,h in enumerate(forests):
    if monotonic() >= deadline:
        print("Unstarted class IDs:", (idx,len(forests)-1))
        break
    ans = search(h)
    stats[ans] += 1
    if ans.endswith("budget"):
        unknown.append((idx,h,ans))
    if ans == "certified counterexample":
        print("Surviving class:",idx,h)
        break
    if (idx+1)%100 == 0:
        print("Processed",idx+1,dict(stats),flush=True)
print("Final class counts:",dict(stats))
print("Strength-cut rounds before joint UNSAT:",sorted(lazy.items()))
print("Budget-limited classes (ID, six Y-row masks on X columns, reason):",unknown)
print("Not started:",len(forests)-sum(stats.values()),"elapsed seconds:",round(monotonic()-start,2))
```
