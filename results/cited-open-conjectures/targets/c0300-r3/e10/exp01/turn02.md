```python
from pathlib import Path
import tempfile, base64, zlib, itertools, time
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx

archive = 'c-pm;v2MdK3`BST)R9mMBFI1k9x^hW+@V1Kf9p|h)53|}Sak%+md@k@b%JH@7xA(4w_>LkxQMceU~qlyynX}>aZp2nIF7e!pX!+eD?;@{0#4aO6~;HaX0)b=L4Z-a^DhcaCpNNK?E}aLV{za(&f-yIQ~U~Fw(-j{zpU}&>Q6|@ffHzy)EEz#L32hBW3-N(r&brtuxZ80oF2lu_;Zu_ynLI2uNG546)hKOTjsKjGw3}hc7QHb>ibv9l+q0Sr>FfhJnc7n%6xeSbh%Png)Vve&_PMtL6wH>UoW>ARDQ0RJx~9U?U%OS)Y~e(cdKpp^b_^HwMP'
work = Path(tempfile.mkdtemp(prefix="claw32-", dir="."))
print("Work directory:", work, flush=True)
src = r'''
import networkx as nx
import itertools, time, base64, zlib
from collections import defaultdict, Counter
from functools import lru_cache
from pathlib import Path
from itertools import combinations
work = Path(__file__).parent

def g6(G):
    return nx.to_graph6_bytes(G, header=False).strip()

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def masks(G):
    return tuple(sum(1<<j for j in G[i]) for i in range(len(G)))

def fromm(A):
    G = nx.Graph()
    G.add_nodes_from(range(len(A)))
    G.add_edges_from((i,j) for i,a in enumerate(A) for j in bits(a) if j>i)
    return G

def oracle(A):
    @lru_cache(None)
    def alpha(m):
        if not m: return 0
        b = m & -m
        v = b.bit_length()-1
        return max(alpha(m^b), 1+alpha((m^b)&~A[v]))
    def sets(m,k,chosen=0):
        if k==0:
            yield chosen
            return
        while m and alpha(m)>=k:
            b = m & -m
            m ^= b
            yield from sets(m & ~A[b.bit_length()-1], k-1, chosen|b)
    return alpha,sets

def invariant(g):
    # Distances plus degrees discriminate most of these small cores.
    d = dict(g.degree())
    return tuple(sorted(tuple(sorted(Counter((s,d[x]) for x,s in
        nx.single_source_shortest_path_length(g,v).items()).items())) for v in g))

class Catalog:
    def __init__(self):
        self.by = defaultdict(list)
        self.index = defaultdict(list)
        self.seen = set()
    def add(self,G):
        code = g6(G)
        if code in self.seen: return False
        self.seen.add(code)
        if not nx.is_connected(G): return False
        key = (len(G), G.number_of_edges(), invariant(G))
        if any(nx.is_isomorphic(G,H) for H in self.index[key]): return False
        self.index[key].append(G)
        self.by[len(G)].append(G)
        return True
    def save(self):
        (work/'cores.g6').write_bytes(b'\n'.join(g6(g) for n in sorted(self.by)
                                                   for g in self.by[n])+b'\n')
    def load(self):
        for line in (work/'cores.g6').read_bytes().splitlines():
            self.add(nx.from_graph6_bytes(line))
    def unions(self,n,low=8):
        if n==0:
            yield ()
        for s in range(low,n+1,8):
            for tail in self.unions(n-s,s):
                for i,G in enumerate(self.by[s]):
                    if tail and tail[0][0]==s and i>tail[0][1]: continue
                    yield ((s,i,G),)+tail
    def disconnected(self,n):
        return [nx.disjoint_union_all([x[2] for x in t]) for t in self.unions(n) if len(t)>1]

def trades(G,r,accept,limit_add=None):
    n=len(G); k=3*n//8
    if limit_add is None: limit_add=r+2
    A=masks(G); full=(1<<n)-1
    E=tuple((u,v) for u in range(n) for v in bits(A[u]) if u<v)
    alpha,sets=oracle(A)
    assert alpha(full)==k
    @lru_cache(None)
    def conflicts(ids):
        U=0
        for i in ids:
            u,v=E[i]; U|=(1<<u)|(1<<v)
        nbr=U
        degsum=0
        for v in bits(U):
            nbr|=A[v]
            degsum+=(A[v]&U).bit_count()
        if degsum!=2*len(ids): return ()
        if U.bit_count()>k+1: return ()
        return tuple(sets(full&~nbr,k+1-U.bit_count(),U))
    outputs=set()
    def emit(B):
        sig=tuple(B)
        if sig in outputs or sig==A: return
        outputs.add(sig)
        H=fromm(sig)
        if nx.is_connected(H) and nx.check_planarity(H)[0]:
            accept(H)
    if r==0:
        sites=[v for v in range(n) if A[v].bit_count()<3]
        for u,v in combinations(sites,2):
            if (A[u]>>v)&1 or A[u]&A[v]: continue
            B=list(A);B[u]|=1<<v;B[v]|=1<<u
            emit(B)
        alpha.cache_clear()
        return
    for cut in combinations(range(len(E)),r):
        B=list(A)
        for i in cut:
            u,v=E[i]; B[u]^=1<<v; B[v]^=1<<u
        sites=[v for v in range(n) if B[v].bit_count()<3]
        # An alternative never needs to restore a cut edge: such a
        # target has a strictly smaller deletion set in the seed.
        opts=[(u,v) for u,v in combinations(sites,2)
              if not ((A[u]>>v)&1) and not (B[u]&B[v])]
        choices=[0]*n
        for i,(u,v) in enumerate(opts):
            choices[u]|=1<<i;choices[v]|=1<<i
        site_mask=sum(1<<v for v in sites)
        req=set(); impossible=False
        for d in range(1,r+1):
            if impossible: break
            for ids in combinations(cut,d):
                if impossible: break
                for S in conflicts(ids):
                    once=twice=0
                    for v in bits(S&site_mask):
                        twice|=once&choices[v];once|=choices[v]
                    if not twice:
                        impossible=True
                        break
                    req.add(twice)
        if impossible: continue
        if not req:
            emit(B); continue
        minimal=[]
        for q in sorted(req,key=int.bit_count):
            if not any((p&q)==p for p in minimal): minimal.append(q)
        visited=set()
        def visit(added,pending):
            if added in visited: return
            visited.add(added)
            if not pending: emit(B); return
            if added.bit_count()>=limit_add: return
            for i in bits(pending[0]):
                u,v=opts[i]
                if max(B[u].bit_count(),B[v].bit_count())==3 or B[u]&B[v]: continue
                B[u]|=1<<v;B[v]|=1<<u
                visit(added|(1<<i),[p for p in pending if not (p>>i)&1])
                B[u]^=1<<v;B[v]^=1<<u
        visit(0,minimal)
    conflicts.cache_clear();alpha.cache_clear()

def grow(C,n,r,target,deadline):
    queue=C.disconnected(n)+C.by[n][:]
    start=len(C.by[n])
    def accept(H):
        if C.add(H): queue.append(H)
    for i,G in enumerate(queue):
        if len(C.by[n])>=target or time.monotonic()>deadline: break
        for d in range(r+1):
            trades(G,d,accept)
            if len(C.by[n])>=target: break
    C.save()
    print("order",n,"radius",r,"parents processed",i+1,"of",len(queue),
          "count",start,"->",len(C.by[n]),"edges",
          sorted(Counter(h.number_of_edges() for h in C.by[n]).items()),flush=True)
'''
(work/"search.py").write_text(src)
(work/"cores.g6").write_bytes(zlib.decompress(base64.b85decode(archive)))
ns = {"__file__":str(work/"search.py")}
exec(src,ns)
C=ns["Catalog"](); C.load()
end=time.monotonic()+240
for n,target in [(16,6),(24,16),(32,84)]:
    ns["grow"](C,n,2,target,end)
    if time.monotonic()>end: break
print("Archive:",base64.b85encode(zlib.compress((work/"cores.g6").read_bytes(),9)).decode())
```
