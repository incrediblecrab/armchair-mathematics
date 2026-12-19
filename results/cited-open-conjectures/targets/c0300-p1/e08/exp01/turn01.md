```python
import itertools, json, shutil, subprocess, tempfile
from pathlib import Path
from collections import Counter
import networkx as nx

work = Path(tempfile.mkdtemp(prefix="fourcut-", dir=".")).resolve()
print("Workspace:", work, flush=True)

lib = r'''
from fractions import Fraction
from math import lcm
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def core():
    G = nx.Graph()
    for i in range(6):
        G.add_edges_from([(i,(i+1)%6), (6+i,6+(i+1)%6),
                          (i,12+2*i), (6+i,13+2*i)])
    G.add_edges_from((12+i,12+(i+1)%12) for i in range(12))
    return G

def ports(emb, edge):
    u,v = edge
    def after(a,b):
        r = list(emb.neighbors_cw_order(a))
        j = r.index(b)
        return [r[(j+1)%3], r[(j+2)%3]]
    p = after(u,v) + after(v,u)
    assert len(set(p)) == 4
    return tuple(p)

def piece(G, edge, p):
    H = G.copy()
    H.remove_nodes_from(edge)
    vs = tuple(sorted(H))
    pos = {v:i for i,v in enumerate(vs)}
    cols = []
    for s in range(16):
        fixed = [p[i] for i in range(4) if s >> i & 1]
        if H.subgraph(fixed).number_of_edges():
            continue
        free = set(H) - set(p)
        for v in fixed:
            free.difference_update(H[v])
        K = nx.complement(H.subgraph(free))
        for C in (nx.find_cliques(K) if free else [[]]):
            cols.append((s, tuple(pos[v] for v in fixed+C)))
    return vs, cols

def integers(x):
    a = [Fraction(float(t)).limit_denominator(10**6) for t in x]
    d = lcm(*(t.denominator for t in a))
    return [int(t*d) for t in a], d

def joint(L,R):
    # Side columns are maximal only among sets with the SAME exact mask.
    sides = [L,R]
    ns = [len(vs) for vs,_ in sides]
    masks = [sorted({s for s,_ in cols}) for _,cols in sides]
    pairs = [(s,t) for s in masks[0] for t in masks[1] if not s&t]
    nu = sum(ns)
    nr = nu+32
    rr,cc,vv,cost = [],[],[],[]
    def col(entries, obj):
        j = len(cost)
        for i,v in entries:
            rr.append(i); cc.append(j); vv.append(v)
        cost.append(obj)
    for k,(_,cols) in enumerate(sides):
        off = k*ns[0]
        for s,I in cols:
            col([(off+i,-1) for i in I]+[(nu+16*k+s,1)],0)
    for s,t in pairs:
        col([(nu+s,-1),(nu+16+t,-1)],1)
    mat = coo_matrix((vv,(rr,cc)),shape=(nr,len(cost))).tocsr()
    res = linprog(cost,A_ub=mat[:nu],b_ub=-np.ones(nu),
                  A_eq=mat[nu:],b_eq=np.zeros(32),method="highs-ds")
    if not res.success:
        raise RuntimeError(res.message)
    x,d = integers(res.x)
    assert min(x)>=0
    bal = [[0]*16 for _ in sides]
    cover = [[0]*n for n in ns]
    j = 0
    for k,(_,cols) in enumerate(sides):
        for s,I in cols:
            h = x[j]; j += 1
            if h:
                bal[k][s] += h
                for i in I: cover[k][i] += h
    mass = sum(x[j:])
    for s,t in pairs:
        h = x[j]; j += 1
        bal[0][s] -= h; bal[1][t] -= h
    assert not any(bal[0]+bal[1]) and min(cover[0]+cover[1])>=d
    q = Fraction(mass,d)
    w,_ = integers(-res.ineqlin.marginals)
    assert min(w)>=0
    opt = []
    for k,(_,cols) in enumerate(sides):
        a = [-1]*16
        for s,I in cols:
            a[s] = max(a[s],sum(w[k*ns[0]+i] for i in I))
        opt.append(a)
    A = max(opt[0][s]+opt[1][t] for s,t in pairs)
    assert A>0 and Fraction(sum(w),A)==q
    return q,w,A,opt
'''
(work/"fourcut.py").write_text(lib)
exec(lib)

G = core()
ok,emb = nx.check_planarity(G)
assert ok and set(dict(G.degree()).values())=={3} and nx.node_connectivity(G)==3
assert not any(nx.triangles(G).values())
sizes = Counter(map(len,nx.find_cliques(nx.complement(G))))
print("Core maximal independent sets by size:", sorted(sizes.items()))
assert max(sizes)==9 and len(G)==24

aut = list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
unseen = {tuple(sorted(e)) for e in G.edges()}
reps, pp, stabilizers = [],[],[]
while unseen:
    e = min(unseen)
    image = lambda a: tuple(sorted(a[v] for v in e))
    orbit = {image(a) for a in aut}
    unseen -= orbit
    p = ports(emb,e)
    reps.append(e); pp.append(p)
    stabilizers.append({tuple(p.index(a[v]) for v in p) for a in aut if image(a)==e})
    print("Deleted edge, orbit size, cyclic ports:",e,len(orbit),p)

D4 = {tuple((s+i*k)%4 for i in range(4)) for s in range(4) for k in (-1,1)}
def compose(a,b): return tuple(a[i] for i in b)
def inverse(a): return tuple(a.index(i) for i in range(4))

from functools import lru_cache
@lru_cache(None)
def P(i,perm):
    return piece(G,reps[i],tuple(pp[i][j] for j in perm))
ident = (0,1,2,3)
hist = Counter()
for i,j in itertools.combinations_with_replacement(range(len(reps)),2):
    todo = set(D4)
    while todo:
        p = min(todo)
        eq = {compose(b,compose(p,a)) for a in stabilizers[i] for b in stabilizers[j]}
        if i==j: eq |= {inverse(t) for t in eq}
        assert eq<=todo
        todo -= eq
        L,R = P(i,ident),P(j,p)
        q,w,A,opt = joint(L,R)
        hist[str(q)] += len(eq)
        print("Self-join",reps[i],reps[j],"matching",p,"multiplicity",len(eq),
              "exact chi_f",q,flush=True)
        if 3*sum(w)>8*A:
            J = nx.Graph()
            for k,(vs,_) in enumerate((L,R)):
                J.add_edges_from((u+24*k,v+24*k) for u,v in G.subgraph(vs).edges())
            J.add_edges_from((pp[i][k],24+pp[j][p[k]]) for k in range(4))
            assert nx.check_planarity(J)[0] and not any(nx.triangles(J).values())
            assert set(dict(J.degree()).values())=={3}
            print("COUNTEREXAMPLE edges",sorted(J.edges()),"weights",dict(zip(sorted(J),w)),
                  "side exact-mask maxima (-1=impossible)",opt,"W",sum(w),"A",A,
                  "D",3*sum(w)-8*A,flush=True)
print("Self-join histogram, before matching stabilizers:",dict(hist),flush=True)

plantri = shutil.which("plantri")
print("Local plantri:",plantri,flush=True)
if plantri:
    for n in range(8,25,2):
        run = subprocess.run([plantri,"-m4","-c3","-d","-g",str(n//2+2)],
                             capture_output=True,check=True,timeout=60)
        rows = run.stdout.replace(b">>graph6<<",b"").splitlines()
        (work/f"cubic{n}.g6").write_bytes(b"\n".join(rows)+b"\n")
        print("Catalogue",n,len(rows),flush=True)
```
