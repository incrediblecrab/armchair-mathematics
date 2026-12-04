```python
import time, random
from collections import Counter
from functools import lru_cache
from itertools import combinations
from fractions import Fraction
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix
from scipy.sparse.csgraph import shortest_path
from pysat.solvers import Solver

start = time.monotonic()
def edge(u,v):
    return min(u,v),max(u,v)

def alpha(G):
    vs = sorted(G)
    ix = {v:i for i,v in enumerate(vs)}
    adj = [sum(1<<ix[u] for u in G[v]) for v in vs]
    @lru_cache(None)
    def f(S):
        if not S: return 0
        T,best = S,-1
        while T:
            b = T & -T
            T ^= b
            N = adj[b.bit_length()-1] & S
            d = N.bit_count()
            if d<=1: return 1+f(S & ~(b|N))
            if d>best: best,p,nbr = d,b,N
        C = front = S & -S
        while front:
            b = front & -front
            front ^= b
            add = adj[b.bit_length()-1] & S & ~C
            C |= add
            front |= add
        if C!=S: return f(C)+f(S^C)
        return max(f(S^p),1+f(S & ~(p|nbr)))
    ans = f((1<<len(vs))-1)
    f.cache_clear()
    return ans

def canon(c):
    return min(tuple(t[j:]+t[:j]) for t in (c,c[::-1]) for j in range(len(t)))

def reconstruct():
    H = nx.cycle_graph(4)
    for i in range(2):
        w,x = i,i+2
        a,b,y,c,d,z = range(len(H),len(H)+6)
        H.add_nodes_from((a,b,y,c,d,z))
        for u,v,L in ((x,a,1),(x,b,1),(y,a,1),(y,b,1),(a,b,11),
                      (y,c,1),(y,d,1),(z,c,1),(z,d,1),(c,d,11),(z,w,7)):
            nx.add_path(H,[u,*range(len(H),len(H)+L-1),v])
    ok,emb = nx.check_planarity(H)
    seen = set()
    F = sorted(canon(emb.traverse_face(u,v,seen)) for u,v in emb.edges if (u,v) not in seen)
    for j in range(12):
        for sign in (-1,1):
            for rot in range(13):
                m = {F[j][h]:F[0][(rot+sign*h)%13] for h in range(13)}
                m.update(zip(sorted(set(H)-m.keys()),range(68,123)))
                G = nx.compose(H,nx.relabel_nodes(H,m))
                if alpha(G)!=56: continue
                faces = F[1:]+[tuple(m[v] for v in c) for h,c in enumerate(F) if h!=j]
                side = {}
                for h,c in enumerate(faces):
                    for u,v in zip(c,c[1:]+c[:1]):
                        side.setdefault(edge(u,v),[]).append(h)
                used = set()
                branches = sorted(v for v in G if G.degree(v)!=2)
                core = []
                for u in branches:
                    for v in sorted(G[u]):
                        if edge(u,v) in used: continue
                        p = [u,v]
                        while G.degree(p[-1])==2:
                            p.append(next(z for z in G[p[-1]] if z!=p[-2]))
                        es = [edge(a,b) for a,b in zip(p,p[1:])]
                        used.update(es)
                        sides = {tuple(sorted(side[e])) for e in es}
                        assert len(sides)==1
                        core.append((branches.index(u),branches.index(p[-1]),len(es),*sides.pop()))
                assert len(used)==143
                return core,(0,j,sign,rot)
core,glue = reconstruct()
print("Self-contained compressed input for subsequent runs (u,v,length,left,right):",core,
      "glue",glue,flush=True)

n = len(core)
L = [r[2] for r in core]
dual = [r[3:] for r in core]
nb = 1+max(max(u,v) for u,v,*_ in core)
G = nx.Graph()
G.add_nodes_from(range(nb))
P = []
adj = [[] for _ in range(nb)]
for i,(u,v,d,*_) in enumerate(core):
    p = [u,*range(len(G),len(G)+d-1),v]
    P.append(p)
    nx.add_path(G,p)
    adj[u].append((v,i)); adj[v].append((u,i))
assert len(G)==123 and G.number_of_edges()==143 and nx.check_planarity(G)[0]
tight = set()
def walk(s,u,V,E,cost):
    for v,e in adj[u]:
        d = cost+L[e]
        if e in E or d>13: continue
        if v==s and d==13:
            tight.add(tuple(sorted((*E,e))))
        elif v>s and v not in V and d<13:
            walk(s,v,V|{v},(*E,e),d)
for s in range(nb): walk(s,s,{s},(),0)
fac = [tuple(i for i,d in enumerate(dual) if f in d) for f in range(22)]
assert len(tight)==96 and all(r in tight for r in fac)
bits = [[i+1]+([n+i+1] if L[i]>=2 else []) for i in range(n)]
fc = [[-z[1],z[0]] for z in bits if len(z)==2]
for row in fac:
    V = [v for i in row for v in bits[i]]
    fc.extend([-a,-b,-c] for a,b,c in combinations(V,3))
    fc.extend(V[:h]+V[h+1:] for h in range(len(V)))
tc = fc+[[bits[i][0] for i in c] for c in sorted(tight)]
D = nx.Graph()
D.add_edges_from(dual)
pairs = sorted(set(dual))
y = {e:2*n+1+h for h,e in enumerate(pairs)}
extra = []
for e in pairs:
    v = [bits[i][0] for i,d in enumerate(dual) if d==e]
    extra.append([-y[e],*v])
    extra.extend([y[e],-a] for a in v)
def short_cycles():
    def rec(s,p):
        u = p[-1]
        if len(p)>=3 and len(p)%2 and p[1]<u and D.has_edge(u,s):
            yield p
        if len(p)<11:
            for v in D[u]:
                if v>s and v not in p:
                    yield from rec(s,p+(v,))
    for s in sorted(D): yield from rec(s,(s,))
def counts(M):
    return tuple(sum(b in M for b in z) for z in bits)
odd_cases = {}
oh = Counter()
with Solver(name="g4",bootstrap_with=fc+extra) as sf, Solver(name="g4",bootstrap_with=tc+extra) as st:
    for c in short_cycles():
        ass = [y[edge(a,b)] for a,b in zip(c,c[1:]+c[:1])]
        facial = sf.solve(assumptions=ass)
        legal = facial and st.solve(assumptions=ass)
        oh[len(c),facial,legal] += 1
        if legal:
            x = counts(set(st.get_model()))
            odd_cases[x] = c
print("Exhaustive odd-component test (shorter odd cycle length,facial-feasible,legal):",
      sorted(oh.items()),"legal witnesses",len(odd_cases),flush=True)

pool = []
complete = False
limit = time.monotonic()+14
with Solver(name="g4",bootstrap_with=tc) as st:
    while len(pool)<40000 and time.monotonic()<limit:
        if not st.solve():
            complete = True
            break
        M = set(st.get_model())
        pool.append(counts(M))
        st.add_clause([-b if b in M else b for z in bits for b in z])
print("Legal compressed factors enumerated:",len(pool),"exhaustive:",complete,flush=True)

# Bag masses describe the full independent-set LP, not a symmetry restriction
# on vertex weights. At fixed old selection take every available new vertex.
width,td = nx.approximation.treewidth_min_fill_in(G)
root = min(td,key=lambda b:(-len(b),sorted(b)))
tree = nx.bfs_tree(td,root)
bags = list(nx.topological_sort(tree))
bi = {b:i for i,b in enumerate(bags)}
pa = [-1 if b==root else bi[next(tree.predecessors(b))] for b in bags]
sep = [0 if j==0 else sum(1<<v for v in b & bags[pa[j]]) for j,b in enumerate(bags)]
own = [next(j for j,b in enumerate(bags) if v in b) for v in G]
eo = {edge(u,v):next(j for j,b in enumerate(bags) if u in b and v in b) for u,v in G.edges}
bm,be = [],[]
for b in bags:
    mm = [0]
    for v in sorted(b): mm += [m|(1<<v) for m in mm]
    bm.append(mm)
    be.append([(e,(1<<e[0])|(1<<e[1])) for e in eo if set(e)<=b])

def verify(x):
    cut = sorted(edge(p[h],p[h+1]) for p,r in zip(P,x) for h in range(r))
    cs = set(cut)
    lab = {0:0}
    for u,v in nx.bfs_edges(G,0): lab[v] = lab[u]^int(edge(u,v) in cs)
    assert all((lab[u]^lab[v])==int((u,v) in cs) for u,v in eo)
    B = G.copy()
    B.remove_edges_from(cut)
    for z,(u,v) in enumerate(cut,len(G)): nx.add_path(B,[u,z,v])
    nv = len(B)
    r,c = [],[]
    for u,v in B.edges:
        r.extend((u,v,u+nv,v+nv)); c.extend((v+nv,u+nv,v,u))
    M = csr_matrix((np.ones(len(r)),(r,c)),shape=(2*nv,2*nv))
    dist = shortest_path(M,unweighted=True,indices=np.arange(nv))
    g = int(min(dist[np.arange(nv),np.arange(nv)+nv]))
    assert g==15 and nv==145 and B.number_of_edges()==165
    assert nx.check_planarity(B)[0] and not nx.number_of_selfloops(B)
    N = nx.DiGraph()
    N.add_nodes_from(("s","t"))
    for v in range(nb): N.add_edge(v,"t",capacity=15)
    total = 0
    for i,(u,v,d,*_) in enumerate(core):
        a = 15-2*(d+x[i])
        if a>0:
            total += a
            N.add_edge("s",("e",i),capacity=a)
            for z in (u,v): N.add_edge(("e",i),z,capacity=100000)
    return cut,total-nx.minimum_cut_value(N,"s","t")

def integers(v):
    f = [Fraction(float(t)).limit_denominator(100000) for t in v]
    den = lcm(*(q.denominator for q in f))
    return [q.numerator*(den//q.denominator) for q in f]

def solve(cut):
    ci = {e:i for i,e in enumerate(cut,len(G))}
    nv = len(G)+len(cut)
    masks,cover,off = [],[],[0]
    for j,b in enumerate(bags):
        bad = [a for e,a in be[j] if e not in ci]
        masks.append([m for m in bm[j] if all(m&a!=a for a in bad)])
        ov = [(v,1<<v) for v in b if own[v]==j]
        oe = [(ci[e],a) for e,a in be[j] if e in ci and eo[e]==j]
        cover.append([[v for v,a in ov if m&a]+[v for v,a in oe if not m&a] for m in masks[-1]])
        off.append(off[-1]+len(masks[-1]))
    er,ec,ev,ur,uc = [],[],[],[],[]
    nr = 0
    for j,mm in enumerate(masks):
        for h,vs in enumerate(cover[j]):
            ur.extend(vs); uc.extend([off[j]+h]*len(vs))
        if j:
            i,s = pa[j],sep[j]
            keys = sorted({m&s for m in mm}|{m&s for m in masks[i]})
            rr = {v:nr+h for h,v in enumerate(keys)}
            nr += len(keys)
            for z,sgn in ((j,1),(i,-1)):
                for h,m in enumerate(masks[z]):
                    er.append(rr[m&s]); ec.append(off[z]+h); ev.append(sgn)
    E = coo_matrix((ev,(er,ec)),shape=(nr,off[-1])).tocsr()
    U = coo_matrix(([-1]*len(ur),(ur,uc)),shape=(nv,off[-1])).tocsr()
    obj = np.zeros(off[-1]); obj[:off[1]] = 1
    res = linprog(obj,A_ub=U,b_ub=-np.ones(nv),A_eq=E,b_eq=np.zeros(nr),
                  bounds=(0,None),method="highs-ds")
    if not res.success: raise RuntimeError(res.message)
    def price(w):
        dp = [[sum(w[v] for v in vs) for vs in row] for row in cover]
        for j in range(len(masks)-1,0,-1):
            i,s = pa[j],sep[j]
            best = {}
            for m,val in zip(masks[j],dp[j]):
                k = m&s
                if k not in best or val>best[k]: best[k] = val
            for h,m in enumerate(masks[i]): dp[i][h] += best[m&s]
        return max(dp[0])
    unit = price([1]*nv)
    w = integers(-res.ineqlin.marginals)
    assert min(w)>=0
    W,A = sum(w),price(w)
    lo = Fraction(W,A)
    mu = integers(res.x)
    hi = None
    if min(mu)>=0:
        bal = [0]*nr
        for r,c,v in zip(er,ec,ev): bal[r] += v*mu[c]
        if not any(bal):
            cov = [0]*nv
            for r,c in zip(ur,uc): cov[r] += mu[c]
            if min(cov)>0: hi = Fraction(sum(mu[:off[1]]),min(cov))
    assert hi is None or lo<=hi
    return unit,lo,hi,(w,W,A) if 6*W>13*A else None

rng = random.Random(603)
rng.shuffle(pool)
ow = list(odd_cases)
rng.shuffle(ow)
todo = list(dict.fromkeys(ow[:64]+pool[:128]))
hist, exhist = Counter(),Counter()
print("pricing queue:",len(todo),"width:",width,flush=True)
for j,x in enumerate(todo):
    if time.monotonic()-start>246: break
    cut,ex = verify(x)
    exhist[ex] += 1
    if ex<=0: continue
    unit,lo,hi,win = solve(cut)
    hist[(bool(x in odd_cases),unit,str(lo),str(hi))] += 1
    if win:
        print("STRICT CERTIFICATE (use compressed base labeling above): cut,w,W,A",cut,*win,flush=True)
        break
    if j in (0,15,63): print("pricing checkpoint",j+1,unit,lo,hi,flush=True)
print("density-excess screen",sorted(exhist.items()))
print("priced (forced odd witness, unit A, exact lower, verified upper)",sorted(hist.items()))
```
