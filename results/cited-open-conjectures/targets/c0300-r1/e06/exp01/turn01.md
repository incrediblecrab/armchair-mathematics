```python
from pathlib import Path
import tempfile, shutil, runpy

work = Path(tempfile.mkdtemp(prefix="ht06-duals-", dir=".")).resolve()
print("Workspace:", work, flush=True)
print("Local generators/compilers:", {x: shutil.which(x) for x in ("plantri", "g++", "clang++")}, flush=True)

source = r'''
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import gzip, json, time
from pysat.solvers import Minisat22

PORTS = {s: [tuple((j+s*k)%3 for k in range(3)) for j in range(3)] for s in (1,-1)}

class Tri:
    def __init__(self, faces):
        self.F = faces
        self.n = len(faces)//2 + 2
        self.link = [{} for _ in range(self.n)]
        edge = {}
        for f, (a,b,c) in enumerate(faces):
            for j,(u,v,w) in enumerate(((a,b,c),(b,c,a),(c,a,b))):
                self.link[u][v] = w
                edge[u,v] = (f,j)
        D, R = [], []
        for a,b,c in faces:
            ports = [edge[b,a],edge[c,b],edge[a,c]]
            D.append(tuple(g for g,k in ports))
            R.append(tuple(k for g,k in ports))
        self.D, self.R = D, R
        self.types = [tuple(sorted(len(self.link[u]) for u in t)) for t in faces]

    def rooted(self, root, j, sign):
        D, R, P = self.D, self.R, PORTS[sign]
        lab = [-1]*len(D)
        lab[root] = 0
        order = [(root,j)]
        code = bytearray()
        for u, entry in order:
            for k in P[entry]:
                v = D[u][k]
                if lab[v] < 0:
                    lab[v] = len(order)
                    order.append((v,R[u][k]))
                code.append(lab[v])
        assert len(order) == len(D)
        return bytes(code)

    def face_key(self, f):
        return min(self.rooted(f,j,s) for s in (1,-1) for j in range(3))

    def key(self):
        freq = Counter(self.types)
        t = min(freq, key=lambda a: (freq[a],a))
        return min(self.face_key(f) for f,x in enumerate(self.types) if x == t)

    def transitive(self):
        if len(set(self.types)) != 1:
            return False
        ref = self.face_key(0)
        return all(self.face_key(f) == ref for f in range(1,len(self.F)))

    def check(self):
        N = list(map(set,self.link))
        assert min(map(len,N)) >= 4
        assert sum(map(len,N)) == 6*self.n-12
        assert all(u != v and u in N[v] and len(N[u]&N[v]) == 2
                   for u in range(self.n) for v in N[u])
        D = list(map(set,self.D))
        assert all(len(ns)==3 and u not in ns and
                   all(u in D[v] and not (ns & D[v]) for v in ns)
                   for u,ns in enumerate(D))

    def splits(self):
        F, new = self.F, self.n
        for u, nxt in enumerate(self.link):
            cyc = [min(nxt)]
            while len(cyc) < len(nxt):
                cyc.append(nxt[cyc[-1]])
            assert nxt[cyc[-1]] == cyc[0] and len(set(cyc)) == len(cyc)
            wedge = {}
            for f,t in enumerate(F):
                if u in t:
                    k = t.index(u)
                    wedge[t[(k+1)%3]] = f
            d = len(cyc)
            for i in range(d):
                for j in range(i+2,d):
                    if j-i == d-1:
                        continue
                    child = list(F)
                    for x in cyc[i:j]:
                        f = wedge[x]
                        child[f] = tuple(new if z==u else z for z in F[f])
                    child.extend(((u,cyc[i],new),(new,cyc[j],u)))
                    yield tuple(child)

def octa():
    return tuple(t for i in range(4) for t in ((4,i,(i+1)%4),(5,(i+1)%4,i)))

def next_level(level):
    unique = {}
    for F in level:
        for child in Tri(F).splits():
            key = Tri(child).key()
            if key not in unique:
                unique[key] = child
    return [unique[key] for key in sorted(unique)]

def alpha(D, weights=None):
    w = weights if weights is not None else [1]*len(D)
    nb = [sum(1<<v for v in ns) for ns in D]
    @cache
    def best(mask):
        if not mask:
            return 0
        b = mask & -mask
        u = b.bit_length()-1
        rest = mask ^ b
        return max(best(rest),w[u]+best(rest & ~nb[u]))
    ans = best((1<<len(D))-1)
    best.cache_clear()
    return ans

SIX = tuple(combinations(range(8),6))
def cover(D):
    n = len(D)
    clauses = [[8*u+c+1 for c in six] for u in range(n) for six in SIX]
    clauses.extend([-8*u-c-1,-8*v-c-1] for u,ns in enumerate(D) for v in ns if u<v for c in range(8))
    # Any exact triple assignment can permute the colors this way on a fixed edge.
    for u,allowed in ((0,{0,1,2}),(D[0][0],{3,4,5})):
        clauses.extend([[8*u+c+1 if c in allowed else -8*u-c-1] for c in range(8)])
    with Minisat22(bootstrap_with=clauses) as sat:
        sat.conf_budget(5000)
        status = sat.solve_limited()
        if status is not True:
            return ("unsat" if status is False else "budget"), None
        pos = set(x for x in sat.get_model() if x>0)
    rows = [0]*8
    for u in range(n):
        colors = [c for c in range(8) if 8*u+c+1 in pos]
        assert len(colors)>=3
        for c in colors[:3]:
            rows[c] |= 1<<u
    assert all(sum((m>>u)&1 for m in rows)==3 for u in range(n))
    assert all(not ((m>>u)&(m>>v)&1) for m in rows for u,ns in enumerate(D) for v in ns)
    return "cover", rows

def save_level(work,n,level):
    with gzip.open(work/f"tri-{n}.jsonl.gz","wt") as out:
        for F in level:
            print(json.dumps(F,separators=(",",":")),file=out)

def load_level(work,n):
    with gzip.open(work/f"tri-{n}.jsonl.gz","rt") as inp:
        return [tuple(map(tuple,json.loads(line))) for line in inp]

def test_level(work,n,level):
    counts, alphas = Counter(), Counter()
    sharp = None
    with gzip.open(work/f"test-{n}.jsonl.gz","wt") as out:
        for i,F in enumerate(level):
            T = Tri(F)
            T.check()
            if T.transitive():
                status,rows,a = "VT",None,None
            else:
                status,rows = cover(T.D)
                a = alpha(T.D)
                alphas[a] += 1
                if 8*a == 3*len(T.D) and sharp is None:
                    sharp = (i,F,rows)
            counts[status] += 1
            print(json.dumps([i,status,a,rows],separators=(",",":")),file=out)
    print("dual order",2*n-4,"classes",len(level),"results",dict(counts),
          "alpha histogram (non-VT)",dict(sorted(alphas.items())),flush=True)
    if sharp:
        print("unweighted equality: index, oriented primal triangles, eight dual masks:",sharp,flush=True)
'''
module = work / "experiment.py"
module.write_text(source)
e = runpy.run_path(str(module))
level = [e["octa"]()]
for n in range(7,15):
    level = e["next_level"](level)
    if n >= 8:
        e["save_level"](work,n,level)
        e["test_level"](work,n,level)
```
