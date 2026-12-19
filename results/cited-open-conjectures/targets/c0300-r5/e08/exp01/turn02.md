```python
from pathlib import Path
import sys
work = Path("/tmp/port-majority-wj4nqwsf")
sys.path.insert(0, str(work))

src = (work/"majority.py").read_text()
a = src.index("    ix = np.flatnonzero")
b = src.index("    for j in range(len(verts)):", a)
src = src[:a] + '''    ix = np.flatnonzero(res.x > 1e-10)
    D,p = scaled([rational(res.x[i]) for i in ix])
    def good():
        return (min(p)>=0 and sum(p)==D and
                all(8*sum(k for k,i in zip(p,ix) if A[j,i]) >= 3*D
                    for j in range(len(verts))))
    if not good():
        from scipy.linalg import qr
        from sympy import Matrix
        from sympy.polys.matrices import DomainMatrix
        tight = np.flatnonzero(abs(res.ineqlin.residual)<1e-9)
        E = np.vstack([np.ones(len(ix),dtype=int), A[np.ix_(tight,ix)]])
        rhs = [8]+[3]*len(tight)
        _,_,perm = qr(E.T.astype(float),pivoting=True,mode="economic")
        keep = perm[:len(ix)]
        K = DomainMatrix.from_Matrix(Matrix(E[keep].tolist()))
        h = DomainMatrix.from_Matrix(Matrix([rhs[i] for i in keep]))
        num,den = K.solve_den(h)
        D,p = scaled([F(int(z),8*int(den)) for z in num.to_Matrix()])
    assert good()
''' + src[b:]
(work/"majority.py").write_text(src)
from majority import *

G = ring(16)
M = maximal_masks(G)
for v in reps(G):
    q,p,d = solve(G,v,M)
    print("ring-16",v,"exact minimum",q,"primal denominator",p[0],
          "dual",(d[0],d[1],{i:x for i,x in d[2].items() if x}),flush=True)
    if q>F(1,2):
        strict_certificate(G,v,d)

catalog = r'''
from majority import *
from collections import Counter
from itertools import combinations
import pickle
from pathlib import Path
BASE = Path(__file__).parent

def plane(G):
    yes,emb = nx.check_planarity(G)
    assert yes
    seen = set()
    faces = [emb.traverse_face(u,v,seen) for u in G for v in G[u] if (u,v) not in seen]
    rot = [tuple(emb.neighbors_cw_order(i)) for i in range(len(G))]
    return rot,faces

def canon(G):
    n = len(G)
    rot,faces = plane(G)
    around = [[] for _ in range(n)]
    for face in faces:
        for i in face:
            around[i].append(len(face))
    def colors(pattern):
        label = {x:i for i,x in enumerate(sorted(set(pattern)))}
        return [label[x] for x in pattern]
    col = colors([tuple(sorted(h)) for h in around])
    while True:
        new = colors([(col[i],tuple(sorted(col[j] for j in rot[i]))) for i in range(n)])
        if new == col: break
        col = new
    counts = Counter(col)
    color = min(counts,key=lambda x:(counts[x],x))
    best = None
    orders = []
    for r in range(n):
        if col[r]!=color: continue
        for start in rot[r]:
            for s in (-1,1):
                order = [r]
                pre = [-1]*n
                pre[r] = start
                lab = [-1]*n
                lab[r] = 0
                code = bytearray()
                for u in order:
                    ns = rot[u]
                    k = ns.index(pre[u])
                    for j in (k,(k+s)%3,(k-s)%3):
                        v = ns[j]
                        if lab[v]<0:
                            lab[v] = len(order)
                            order.append(v)
                            pre[v] = u
                        code.append(lab[v])
                key = bytes(code)
                if best is None or key<best:
                    best,orders = key,[order]
                elif key==best:
                    orders.append(order)
    inv = [orders[0].index(i) for i in range(n)]
    aut = [tuple(order[j] for j in inv) for order in orders]
    return best,aut,faces

def edge(u,v):
    return (u,v) if u<v else (v,u)

def moves(aut,faces,k):
    pool = set()
    for f in faces:
        E = [edge(f[i-1],f[i]) for i in range(len(f))]
        pool.update(tuple(sorted(x)) for x in combinations(E,k))
    while pool:
        x = min(pool)
        yield x
        pool.difference_update(tuple(sorted(edge(p[a],p[b]) for a,b in x)) for p in aut)

def insert(G,x):
    H = G.copy()
    n = len(G)
    for j,(a,b) in enumerate(x):
        H.remove_edge(a,b)
        H.add_edges_from([(a,n+j),(b,n+j)])
    if len(x)==2:
        H.add_edge(n,n+1)
    else:
        H.add_edges_from((n+3,n+j) for j in range(3))
    return H

def generate():
    gen = [nx.complete_graph(4)]
    parents = {}
    for n in range(6,17,2):
        nxt = {}
        for G in gen:
            _,aut,faces = canon(G)
            for x in moves(aut,faces,2):
                H = insert(G,x)
                key,_,f = canon(H)
                nxt.setdefault(key,H)
                if min(map(len,f))>=4 and not any(nx.triangles(H).values()):
                    parents.setdefault(key,(f"poly-{n}-{key.hex()}",H))
        gen = list(nxt.values())
        print("polyhedra",n,len(gen),"cumulative triangle-free",len(parents),flush=True)
    roots = {}
    for L in (8,12,16):
        H = ring(L)
        key = canon(H)[0]
        roots[key] = (f"R{L}",H)
    parents.update(roots)
    assert len(parents)==23
    data = [list(parents.values())]
    gen = roots
    allkeys = set(parents)
    for depth in (1,2):
        nxt = {}
        count = 0
        for name,G in gen.values():
            _,aut,faces = canon(G)
            for x in moves(aut,faces,3):
                count += 1
                H = insert(G,x)
                key = canon(H)[0]
                nxt.setdefault(key,(f"{name}/{x}",H))
        data.append([a for k,a in nxt.items() if k not in allkeys])
        allkeys.update(nxt)
        gen = nxt
        print("tripod depth",depth,"move orbits",count,"distinct parents",len(nxt),
              "not already catalogued",len(data[-1]),flush=True)
    with (BASE/"catalog.pkl").open("wb") as f:
        pickle.dump(data,f)
    for level in data:
        print("sizes",sorted(Counter(len(G) for _,G in level).items()),flush=True)
'''
(work/"catalog.py").write_text(catalog)
from catalog import generate
generate()
```
