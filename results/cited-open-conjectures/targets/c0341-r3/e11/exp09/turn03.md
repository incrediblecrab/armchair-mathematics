```python
import itertools as it
import math
import time
from collections import Counter
from fractions import Fraction
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix
from scipy.sparse.csgraph import floyd_warshall

start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
F = [t for t in it.combinations(range(12),3) if all(e in ix for e in it.combinations(t,2))]
D = nx.Graph()
D.add_nodes_from(range(20))
for a,b in it.combinations(range(20),2):
    e = tuple(sorted(set(F[a]) & set(F[b])))
    if len(e)==2:
        D.add_edge(a,b,cross=ix[e])
slits = []
for a in D:
    dist = nx.single_source_shortest_path_length(D,a)
    b, = [v for v in D if dist[v]==max(dist.values())]
    if a<b:
        slits.extend(sorted(nx.all_shortest_paths(D,a,b)))
perms = sorted(tuple(f[v] for v in range(12))
               for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
p0 = np.array(list(map(int,"332111344344331323434123411142")),dtype=int)
base = np.array(list(map(int,"432434111134112233132212414344")),dtype=int)
profiles = [np.r_[p0,base[[ix[tuple(sorted((f[u],f[v])))] for u,v in E]]] for f in perms]

def girth(u,v,p,g):
    a = np.r_[u,u+24,u,u+24]
    b = np.r_[v,v+24,v+24,v]
    w = np.r_[2*p,2*p,g-2*p,g-2*p]
    d = floyd_warshall(csr_matrix((w,(a,b)),shape=(48,48)),directed=False)
    return int(np.diag(d[:24,24:]).min())

def reducible(u,v,p,tr):
    U = nx.Graph()
    U.add_nodes_from(range(24))
    U.add_edges_from(zip(u[p==4],v[p==4]))
    if not nx.is_bipartite(U):
        return False
    color = nx.bipartite.color(U)
    comp = np.empty(24,dtype=np.uint32)
    for i,c in enumerate(nx.connected_components(U)):
        comp[list(c)]=i
    flips = (2*np.arange(1<<int(comp.max()),dtype=np.uint32))[:,None]
    z = ((flips>>comp)&1).astype(np.int8)^np.array([color[i] for i in range(24)],dtype=np.int8)
    q = p.astype(np.int8)-(z[:,u]^z[:,v])
    a,b,c = (q[:,j] for j in tr.T)
    ok = ((a<=b+c)&(b<=a+c)&(c<=a+b)&(a+b+c<=7)).all(axis=1)
    return any(girth(u,v,q[i],7)>=7 for i in np.flatnonzero(ok))

cores = []
survivors = []
stats = Counter()
for si,path in enumerate(slits):
    cross = {D[a][b]["cross"] for a,b in zip(path,path[1:])}
    edges = [(u+12*s,v+12*(s^(j in cross))) for s in (0,1) for j,(u,v) in enumerate(E)]
    cores.append(edges)
    H = nx.Graph(edges)
    assert nx.is_connected(H) and nx.check_planarity(H)[0]
    lookup = {tuple(sorted(e)):i for i,e in enumerate(edges)}
    tr = np.array([[lookup[e] for e in it.combinations(t,2)] for t in it.combinations(range(24),3)
                   if all(e in lookup for e in it.combinations(t,2))])
    u,v = np.array(edges).T
    for pi,p in enumerate(profiles):
        assert np.max(np.abs(p[:30]-p[30:]))>=2
        g = girth(u,v,p,9)
        stats[g]+=1
        if g==9 and not reducible(u,v,p,tr):
            survivors.append((si,pi))
print("screen",dict(stats),"irreducibles",survivors,"seconds",round(time.monotonic()-start,1),flush=True)
assert len(survivors)==35

def integer_versions(x):
    for cap in (60,500,5000,50000,500000,5000000,20000000):
        fs = [Fraction(float(t)).limit_denominator(cap) for t in x]
        den = math.lcm(*(f.denominator for f in fs))
        if den<=10**12:
            yield den,np.array([f.numerator*(den//f.denominator) for f in fs],dtype=np.int64)

def price(edges,p):
    q = 4-p
    width,tree = nx.approximation.treewidth_min_fill_in(nx.Graph(edges))
    root = min(tree,key=lambda b:(len(b),sorted(b)))
    bags = [root]
    par = [-1]
    for b,c in nx.bfs_edges(tree,root):
        par.append(bags.index(b))
        bags.append(c)
    units = [e for e,l in zip(edges,p) if l==4]
    masks = []
    for b in bags:
        a = np.array([0],dtype=np.int64)
        for v in sorted(b):
            a = np.r_[a,a|(1<<v)]
        for u,v in units:
            if u in b and v in b:
                a = a[((a>>u)&(a>>v)&1)==0]
        masks.append(a)
    off = np.cumsum([0]+[len(m) for m in masks])
    ai = int(off[-1])
    ids = [np.arange(off[i],off[i+1]) for i in range(len(bags))]
    def owner(vs):
        return min((i for i,b in enumerate(bags) if all(v in b for v in vs)),
                   key=lambda i:len(masks[i]))
    vo = [owner((v,)) for v in range(24)]
    eo = [owner(e) for e in edges]
    eqdata = ([],[],[])
    iqdata = ([],[],[])
    rhs,ub = [],[]
    def put(data,row,ind,coef):
        rows,cols,vals = data
        ind = np.atleast_1d(ind)
        rows.extend(np.broadcast_to(row,ind.shape))
        cols.extend(ind)
        vals.extend(np.broadcast_to(coef,ind.shape))
    for v,b in enumerate(vo):
        put(eqdata,len(rhs),ids[b][((masks[b]>>v)&1)!=0],1)
        rhs.append(1)
    put(eqdata,len(rhs),ids[0],1)
    put(eqdata,len(rhs),ai,-1)
    rhs.append(0)
    seps = [None]
    for i,b in enumerate(par[1:],1):
        sep = sum(1<<v for v in bags[i]&bags[b])
        ka,kb = masks[i]&sep,masks[b]&sep
        keys = np.unique(ka)
        assert np.array_equal(keys,np.unique(kb))
        ka,kb = np.searchsorted(keys,ka),np.searchsorted(keys,kb)
        seps.append((ka,kb,len(keys)))
        put(eqdata,len(rhs)+ka,ids[i],1)
        put(eqdata,len(rhs)+kb,ids[b],-1)
        rhs.extend([0]*len(keys))
    even,odd = [],[]
    for j,((u,v),b) in enumerate(zip(edges,eo)):
        joint = ids[b][((masks[b]>>u)&(masks[b]>>v)&1)!=0]
        even.append(len(ub))
        put(iqdata,len(ub),ai,-p[j])
        put(iqdata,len(ub),joint,-1)
        ub.append(-2*p[j]-1)
        if q[j]:
            odd.append(len(ub))
            put(iqdata,len(ub),ai,-q[j])
            put(iqdata,len(ub),joint,1)
            ub.append(-2*q[j])
        else:
            odd.append(-1)
    def sparse(data,n):
        r,c,v = data
        return coo_matrix((np.array(v,dtype=np.int64),(r,c)),shape=(n,ai+1)).tocsr()
    eq,iq = sparse(eqdata,len(rhs)),sparse(iqdata,len(ub))
    rhs,ub = np.array(rhs),np.array(ub)
    obj = np.zeros(ai+1)
    obj[ai]=1
    sol = linprog(obj,A_ub=iq,b_ub=ub,A_eq=eq,b_eq=rhs,method="highs-ds",
                  options={"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
    if not sol.success:
        raise RuntimeError(sol.message)
    y0 = -sol.ineqlin.marginals[even]
    w0 = np.array([-sol.ineqlin.marginals[j] if j>=0 else 0 for j in odd])
    t0 = sol.eqlin.marginals[:24].copy()
    for (u,v),a in zip(edges,y0):
        t0[u]+=a
        t0[v]+=a
    lower = upper = details = upperdata = None
    for _,ww in integer_versions(np.r_[t0,y0,w0]):
        if min(ww)<0 or not np.any(ww):
            continue
        ww//=math.gcd(*ww.tolist())
        t,y,w = np.split(ww,[24,84])
        z = t.copy()
        for (u,v),a in zip(edges,y):
            z[u]-=a
            z[v]-=a
        sc = [np.zeros(len(m),dtype=np.int64) for m in masks]
        for v,b in enumerate(vo):
            sc[b]+=z[v]*((masks[b]>>v)&1)
        for j,((u,v),b) in enumerate(zip(edges,eo)):
            sc[b]+=(y[j]-w[j])*((masks[b]>>u)&(masks[b]>>v)&1)
        for i in reversed(range(1,len(bags))):
            ka,kb,n = seps[i]
            best = np.full(n,-2**62,dtype=np.int64)
            np.maximum.at(best,ka,sc[i])
            sc[par[i]]+=best[kb]
        A = int(max(sc[0])+p@y+q@w)
        W = int(t.sum()+(2*p-1)@y+(2*q)@w)
        val = Fraction(W,A)
        if lower is None or val>lower:
            lower = val
            details = (W,A,[[(j,int(a)) for j,a in enumerate(l) if a] for l in (t,y,w)])
        if abs(float(val)-sol.fun)<1e-9:
            break
    for den,xx in integer_versions(sol.x):
        if min(xx)<0 or np.any(eq@xx!=den*rhs) or np.any(iq@xx>den*ub):
            continue
        total = int(xx[ai])
        tables = [xx[ix].copy() for ix in ids]
        law = Counter()
        while np.any(tables[0]):
            choice = [int(np.flatnonzero(tables[0])[0])]
            for i in range(1,len(bags)):
                ka,kb,n = seps[i]
                wanted = kb[choice[par[i]]]
                choice.append(int(np.flatnonzero((ka==wanted)&(tables[i]>0))[0]))
            amt = int(min(tab[c] for tab,c in zip(tables,choice)))
            mask = 0
            for m,tab,c in zip(masks,tables,choice):
                mask |= int(m[c])
                tab[c]-=amt
            law[mask]+=amt
        assert sum(law.values())==total and all(not np.any(tab) for tab in tables)
        assert all(sum(a for m,a in law.items() if m>>v&1)==den for v in range(24))
        for (u,v),l in zip(edges,p.tolist()):
            r = sum(a for m,a in law.items() if (m>>u)&(m>>v)&1)
            assert den-r<=l*(total-2*den) and r<=(4-l)*(total-2*den)
        upper,upperdata = Fraction(total,den),(total,den,law)
        break
    return lower,upper,details,upperdata,width,sol.fun

tally = Counter()
winners = {}
for s,i in survivors:
    lo,hi,det,law,width,approx = price(cores[s],profiles[i])
    tally[(lo,hi)]+=1
    print("price",s,i,str(lo),str(hi),"W,A",det[:2] if det else None,
          "colors",law[:2] if law else None,"width",width,"approx",approx,
          "seconds",round(time.monotonic()-start,1),flush=True)
    if lo is not None and hi==lo:
        if lo not in winners or len(law[2])<len(winners[lo][3][2]):
            winners[lo] = (s,i,det,law)
print("exact distribution",[(str(l),str(h),n) for (l,h),n in tally.items()])
if winners:
    val = max(winners)
    s,i,det,law = winners[val]
    print("strongest",str(val),"indices",s,i,"slit",[F[j] for j in slits[s]],
          "permutation",perms[i],"upper-sheet labels","".join(map(str,profiles[i][30:])),
          "W,A,sparse terminal/even/odd weights",det,
          "palette a,b",law[:2],"mask:multiplicity",sorted(law[2].items()))
```
