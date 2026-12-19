```python
import sys, tempfile, pickle, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="twoport-"))
print("WORK", work, flush=True)
(work / "twoport.py").write_text(r'''
from itertools import combinations, permutations
from functools import lru_cache
import networkx as nx
from pysat.solvers import Minisat22

# Tuple order: (first port, second port, first exterior, second exterior).
P = tuple(tuple(map(int,s)) for s in ("0011","0012","0110","0112","0120","0122","0123"))
def canon(t):
    d = {}
    return tuple(d.setdefault(x,len(d)) for x in t)
def perm_mask(m, indices):
    return sum(1 << P.index(canon(tuple(p[i] for i in indices)))
               for j,p in enumerate(P) if m & (1 << j))
REV = tuple(perm_mask(m,(1,0,3,2)) for m in range(128))
MATE = tuple(perm_mask(m,(2,3,0,1)) for m in range(128))
CLOSE = 1 << P.index((0,1,1,0))

def census(n):
    # Generate every connected cubic graph labelled in BFS discovery order.
    # After recording a representative, suppress all its BFS labellings.
    a = [0]*n
    seen = set()
    graphs = []
    def record():
        code = tuple(a)
        if code in seen:
            return
        E = tuple((i,j) for i in range(n) for j in range(i+1,n) if a[i] >> j & 1)
        graphs.append(E)
        adj = [[j for j in range(n) if a[i] >> j & 1] for i in range(n)]
        def label(q, used, i):
            if i == n:
                inv = [0]*n
                for j,v in enumerate(q):
                    inv[v] = 1 << j
                seen.add(tuple(sum(inv[w] for w in adj[v]) for v in q))
                return
            fresh = tuple(w for w in adj[q[i]] if not (used >> w & 1))
            nxt = used | sum(1 << w for w in fresh)
            for s in permutations(fresh):
                label(q+s,nxt,i+1)
        for root in range(n):
            label((root,),1 << root,0)
        assert code in seen
    def visit(i,k):
        if i == n:
            record()
            return
        if i == k:
            return
        d = 3-a[i].bit_count()
        avail = [j for j in range(i+1,k) if a[j].bit_count() < 3]
        for old in range(max(0,d-(n-k)),min(d,len(avail))+1):
            end = k+d-old
            new = tuple(range(k,end))
            for s in combinations(avail,old):
                js = s+new
                bits = sum(1 << j for j in js)
                a[i] ^= bits
                for j in js:
                    a[j] ^= 1 << i
                visit(i+1,end)
                for j in js:
                    a[j] ^= 1 << i
                a[i] ^= bits
    visit(0,1)
    return graphs

@lru_cache(None)
def edge_perms(n,E):
    g = nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from(E)
    ix = {e:i for i,e in enumerate(E)}
    return tuple(tuple(ix[tuple(sorted((p[u],p[v])))] for u,v in E)
                 for p in nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter())

def cut_orbits(n,E,k):
    autos = edge_perms(n,E)
    done = set()
    for cut in combinations(range(len(E)),k):
        if cut not in done:
            orb = {tuple(sorted(p[i] for i in cut)) for p in autos}
            done.update(orb)
            yield cut,len(orb)

class Cut:
    def __init__(self,n,E,cut):
        self.N = N = n+2*len(cut)
        self.eq = {(i,j):s for s,(i,j) in enumerate(combinations(range(N),2),1)}
        self.base = len(self.eq)
        self.cl = []
        self.used = set()
        self.st = []
        nb = [[] for _ in range(n)]
        ci = {e:k for k,e in enumerate(cut)}
        for e,(u,v) in enumerate(E):
            if e in ci:
                k = ci[e]
                x,y = n+2*k,n+2*k+1
                nb[u].append(x)
                nb[v].append(y)
                self.cl.extend([[-self.lit(u,x)],[-self.lit(v,y)]])
            else:
                nb[u].append(v)
                nb[v].append(u)
                self.cl.append([-self.lit(u,v)])
        for a,b,c in nb:
            q = [self.lit(a,b),self.lit(a,c),self.lit(b,c)]
            self.cl.append(q)
            self.cl.extend([-x,-y] for x,y in combinations(q,2))
        for k,e in enumerate(cut):
            t = (*E[e],n+2*k,n+2*k+1)
            self.st.append(tuple(tuple(self.lit(t[i],t[j])*(1 if p[i]==p[j] else -1)
                                       for i,j in combinations(range(4),2)) for p in P))
    def lit(self,i,j):
        key = (i,j) if i<j else (j,i)
        self.used.add(key)
        return self.eq[key]
    def solver(self,four):
        s = Minisat22(bootstrap_with=self.cl)
        if not four:
            # Equivalence relations on all sites are exactly unrestricted partitions.
            for i,j,k in combinations(range(self.N),3):
                a,b,c = self.eq[i,j],self.eq[i,k],self.eq[j,k]
                s.add_clause([-a,-b,c])
                s.add_clause([-a,b,-c])
                s.add_clause([a,-b,-c])
        else:
            def col(i,k):
                return self.base+4*i+k+1
            for i in range(self.N):
                q = [col(i,k) for k in range(4)]
                s.add_clause(q)
                for x,y in combinations(q,2):
                    s.add_clause([-x,-y])
            for i,j in self.used:
                a = self.eq[i,j]
                for k in range(4):
                    x,y = col(i,k),col(j,k)
                    s.add_clause([-x,-y,a])
                    s.add_clause([-a,-x,y])
            s.add_clause([col(0,0)])
        return s

def seed_sig(n,E,e):
    c = Cut(n,E,(e,))
    with c.solver(True) as s:
        f = sum(1 << j for j,a in enumerate(c.st[0]) if s.solve(assumptions=a))
    u = f
    if f != 127:
        with c.solver(False) as s:
            for j,a in enumerate(c.st[0]):
                if not (f >> j & 1) and s.solve(assumptions=a):
                    u |= 1 << j
    return f,u
''')
sys.path.insert(0,str(work))
from twoport import *

t0 = time.monotonic()
bases = {}
for n,want in [(4,1),(6,2),(8,5),(10,19),(12,85)]:
    bases[n] = census(n)
    assert len(bases[n]) == want, (n,len(bases[n]))
    print("CENSUS",n,want,flush=True)
gp = set()
for i in range(7):
    gp.update(tuple(sorted(e)) for e in ((i,(i+1)%7),(i,7+i),(7+i,7+(i+2)%7)))
bases[14] = [tuple(sorted(gp))]
with (work/"bases.pkl").open("wb") as fd:
    pickle.dump(bases,fd)

best = {}
freq = {}
for n,graphs in bases.items():
    norb = 0
    for g,E in enumerate(graphs):
        for (e,),mult in cut_orbits(n,E,1):
            norb += 1
            f,u = seed_sig(n,E,e)
            for rev,(a,b) in enumerate(((f,u),(REV[f],REV[u]))):
                freq[a,b] = freq.get((a,b),0)+mult
                best.setdefault((a,b),(n,g,e,rev))
                assert not (a & ~b)
                assert not ((b & CLOSE) and not (a & CLOSE)), (n,g,e,a,b)
    print("SEEDS",n,"unoriented edge orbits",norb,"cumulative pairs",len(best),flush=True)

with (work/"seeds.pkl").open("wb") as fd:
    pickle.dump((best,freq),fd)
print("MASKS (four, unrestricted): oriented count, smallest seed (n,graph,edge,reverse)")
for k in sorted(best):
    print(k,freq[k],best[k])
print("RESTORATION_BIT",CLOSE,"ELAPSED",round(time.monotonic()-t0,2),flush=True)
```
