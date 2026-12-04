```python
import time
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, product
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from pysat.solvers import Solver

start = time.monotonic()
def edge(u,v): return (min(u,v),max(u,v))
def canon(c):
    c = list(c)
    return min(tuple(t[j:]+t[:j]) for t in (c,c[::-1]) for j in range(len(t)))

# Search the prioritized odd-component case across other near-miss bases,
# not just other cuts on the reflected zero-shift double.
H = nx.cycle_graph(4)
for i in range(2):
    w,x = i,i+2
    a,b,y,c,d,z = range(len(H),len(H)+6)
    H.add_nodes_from((a,b,y,c,d,z))
    for u,v,h in ((x,a,1),(x,b,1),(y,a,1),(y,b,1),(a,b,11),
                  (y,c,1),(y,d,1),(z,c,1),(z,d,1),(c,d,11),(z,w,7)):
        nx.add_path(H,[u,*range(len(H),len(H)+h-1),v])
ok,emb = nx.check_planarity(H)
seen = set()
F = sorted(canon(emb.traverse_face(u,v,seen)) for u,v in emb.edges if (u,v) not in seen)
assert ok and len(F)==12 and all(len(f)==13 for f in F)
nbmask = [sum(1<<v for v in H[u]) for u in range(len(H))]
@lru_cache(None)
def alpha(S):
    if not S: return 0
    T,best = S,-1
    while T:
        b = T & -T
        T ^= b
        N = nbmask[b.bit_length()-1] & S
        d = N.bit_count()
        if d<=1: return 1+alpha(S & ~(b|N))
        if d>best: best,p,nb=d,b,N
    return max(alpha(S^p),1+alpha(S & ~(p|nb)))
masks = [s for s in range(1<<13) if not s & (((s<<1)&8191)|(s>>12))]
private = []
for face in F:
    outside = ((1<<68)-1)^sum(1<<v for v in face)
    vals = {}
    for s in masks:
        T = outside
        for h,v in enumerate(face):
            if (s>>h)&1: T &= ~nbmask[v]
        vals[s] = alpha(T)
    private.append(vals)
alpha.cache_clear()
trans = {(t,r):{s:sum(1<<((r+t*h)%13) for h in range(13) if (s>>h)&1) for s in masks}
         for t,r in product((-1,1),range(13))}
near = set()
for i,j,t,r in product(range(12),range(12),(-1,1),range(13)):
    p,q = private[i],private[j]
    if max(s.bit_count()+q[s]+p[a] for s,a in trans[t,r].items())==56:
        near.add((i,j,t,r))
assert len(near)==2112

# Quotient only by explicit H isomorphisms and exchange of the copies.
# Which selected face is used matters; the rest of the embedding need not
# be preserved. In any embedding, an odd dual component is equivalent to
# G-D not bipartite: the component's merged face has odd boundary length.
moves = [set() for f in F]
fi = {f:i for i,f in enumerate(F)}
for mp in nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter():
    for i,f in enumerate(F):
        g = [mp[v] for v in f]
        j = fi.get(canon(g))
        if j is None: continue
        r = F[j].index(g[0])
        t = 1 if F[j][(r+1)%13]==g[1] else -1
        assert all(F[j][(r+t*h)%13]==v for h,v in enumerate(g))
        moves[i].add((j,t,r))
todo = set(near)
groups = []
while todo:
    rep = min(todo)
    todo.remove(rep)
    stack = [rep]; size = 1
    while stack:
        i,j,t,r = stack.pop()
        cand = [(j,i,t,(-t*r)%13)]
        cand += [(ii,j,a*t,(b+a*r)%13) for ii,a,b in moves[i]]
        cand += [(i,jj,t*a,(r-t*a*b)%13) for jj,a,b in moves[j]]
        for z in cand:
            assert z in near
            if z in todo:
                todo.remove(z); stack.append(z); size+=1
    groups.append((rep,size))
groups.sort(key=lambda q:(-q[1],q[0]))
print("alpha=56 labeled gluings, explicit equivalence groups:",
      len(near),len(groups),"setup seconds",round(time.monotonic()-start,1),flush=True)

def odd_factor(rep):
    i,j,t,r = rep
    mp = {F[j][h]:F[i][(r+t*h)%13] for h in range(13)}
    mp.update(zip(sorted(set(H)-mp.keys()),range(68,123)))
    G = nx.compose(H,nx.relabel_nodes(H,mp))
    faces = [f for k,f in enumerate(F) if k!=i]+[
        tuple(mp[v] for v in f) for k,f in enumerate(F) if k!=j]
    side = defaultdict(list)
    for k,f in enumerate(faces):
        for u,v in zip(f,f[1:]+f[:1]): side[edge(u,v)].append(k)
    P,dual,used = [],[],set()
    branches = sorted(v for v in G if G.degree(v)!=2)
    adj = {v:[] for v in branches}
    for u in branches:
        for v in sorted(G[u]):
            if edge(u,v) in used: continue
            p = [u,v]
            while G.degree(p[-1])==2:
                p.append(next(z for z in G[p[-1]] if z!=p[-2]))
            es = [edge(a,b) for a,b in zip(p,p[1:])]
            used.update(es)
            sides = {tuple(sorted(side[e])) for e in es}
            assert len(sides)==1 and u!=p[-1]
            dual.append(sides.pop())
            k = len(P); w = p[-1]; h = len(es)
            adj[u].append((w,k,h)); adj[w].append((u,k,h))
            P.append(p)
    assert len(used)==143 and len(G)==123
    tight = set()
    def walk(s,u,visited,es,h):
        for v,k,d in adj[u]:
            hh = h+d
            if k in es or hh>13: continue
            if v==s:
                if hh%2:
                    assert hh==13
                    tight.add(tuple(sorted((*es,k))))
            elif v>s and v not in visited and hh<13:
                walk(s,v,visited|{v},(*es,k),hh)
    for s in branches: walk(s,s,{s},(),0)
    m = len(P)
    bits = [[k+1]+([m+k+1] if len(p)>=3 else []) for k,p in enumerate(P)]
    cnf = [[-z[1],z[0]] for z in bits if len(z)==2]
    for f in range(22):
        row = tuple(k for k,d in enumerate(dual) if f in d)
        assert row in tight
        V = [v for k in row for v in bits[k]]
        cnf.extend([-a,-b,-c] for a,b,c in combinations(V,3))
        cnf.extend(V[:h]+V[h+1:] for h in range(len(V)))
    cnf.extend([bits[k][0] for k in c] for c in sorted(tight))
    # Mark an arbitrary union of dual components. Such a union has odd
    # order iff an odd component exists. Fix tag[0]=0 by complementation.
    tag = [2*m+1+f for f in range(22)]
    for k,(a,b) in enumerate(dual):
        z = bits[k][0]
        cnf += [[-z,-tag[a],tag[b]],[-z,tag[a],-tag[b]]]
    cnf.append([-tag[0]])
    old = tag[0]
    for f in range(1,22):
        a,b,c = old,tag[f],tag[-1]+f
        cnf += [[a,b,-c],[-a,-b,-c],[a,-b,c],[-a,b,c]]
        old = c
    cnf.append([old])
    with Solver(name="g4",bootstrap_with=cnf) as sat:
        if not sat.solve(): return len(tight),None
        M = set(sat.get_model())
    x = [sum(v in M for v in z) for z in bits]
    cut = sorted(edge(p[h],p[h+1]) for k,p in enumerate(P) for h in range(x[k]))
    assert len(cut)==22
    B = G.copy(); B.remove_edges_from(cut)
    assert not nx.is_bipartite(B)
    for v,(a,b) in enumerate(cut,123): nx.add_path(B,[a,v,b])
    assert len(B)==145 and B.number_of_edges()==165 and nx.check_planarity(B)[0]
    cs = set(cut); lab = {0:0}
    for a,b in nx.bfs_edges(G,0): lab[b] = lab[a]^int(edge(a,b) in cs)
    assert all(lab[a]^lab[b]==int(edge(a,b) in cs) for a,b in G.edges)
    ds = np.full((290,290),10000,dtype=np.int32)
    np.fill_diagonal(ds,0)
    for a,b in B.edges:
        ds[a,b+145]=ds[b+145,a]=ds[b,a+145]=ds[a+145,b]=1
    for v in range(290): ds=np.minimum(ds,ds[:,v,None]+ds[None,v,:])
    assert int(np.diag(ds[:145,145:]).min())==15
    N = nx.DiGraph()
    N.add_nodes_from(("s","t"))
    for v in branches: N.add_edge(v,"t",capacity=15)
    total = 0
    for k,p in enumerate(P):
        c = 15-2*(len(p)-1+x[k])
        if c<=0: continue
        total += c
        N.add_edge("s",("e",k),capacity=c)
        for v in (p[0],p[-1]): N.add_edge(("e",k),v,capacity=10000)
    ex = total-nx.minimum_cut_value(N,"s","t")
    return len(tight),(G,cut,ex)

def price(G,cut):
    ci = {e:i for i,e in enumerate(cut,len(G))}
    nv = len(G)+len(cut)
    _,T = nx.approximation.treewidth_min_fill_in(G)
    root = max(T,key=len)
    tr = nx.bfs_tree(T,root)
    bags = list(nx.topological_sort(tr))
    idx = {b:i for i,b in enumerate(bags)}
    pa = [-1 if b==root else idx[next(tr.predecessors(b))] for b in bags]
    sep = [0 if j==0 else sum(1<<v for v in b & bags[pa[j]]) for j,b in enumerate(bags)]
    own = {v:next(i for i,b in enumerate(bags) if v in b) for v in G}
    eo = {edge(u,v):next(i for i,b in enumerate(bags) if u in b and v in b) for u,v in G.edges}
    masks,cover,off = [],[],[0]
    for j,b in enumerate(bags):
        mm = [0]
        for v in b: mm += [a|(1<<v) for a in mm]
        forbidden = [(1<<u)|(1<<v) for u,v in eo if u in b and v in b and (u,v) not in ci]
        mm = [a for a in mm if all(a&f!=f for f in forbidden)]
        old = [(v,1<<v) for v in b if own[v]==j]
        new = [(ci[u,v],(1<<u)|(1<<v)) for u,v in ci if eo[u,v]==j]
        cover.append([[v for v,f in old if a&f]+[v for v,f in new if not a&f] for a in mm])
        masks.append(mm); off.append(off[-1]+len(mm))
    er,ec,ev,ur,uc = [],[],[],[],[]
    nr = 0
    for j,mm in enumerate(masks):
        for h,vs in enumerate(cover[j]):
            ur.extend(vs); uc.extend([off[j]+h]*len(vs))
        if j:
            i,s = pa[j],sep[j]
            keys = {a&s for a in mm}|{a&s for a in masks[i]}
            rr = {a:nr+h for h,a in enumerate(sorted(keys))}
            nr += len(keys)
            for z,sgn in ((j,1),(i,-1)):
                for h,a in enumerate(masks[z]):
                    er.append(rr[a&s]); ec.append(off[z]+h); ev.append(sgn)
    E = coo_matrix((ev,(er,ec)),shape=(nr,off[-1])).tocsr()
    U = coo_matrix(([-1]*len(ur),(ur,uc)),shape=(nv,off[-1])).tocsr()
    obj = np.zeros(off[-1]); obj[:off[1]]=1
    res = linprog(obj,A_ub=U,b_ub=-np.ones(nv),A_eq=E,b_eq=np.zeros(nr),method="highs-ds")
    if not res.success: raise RuntimeError(res.message)
    def integers(values):
        f = [Fraction(float(t)).limit_denominator(10**6) for t in values]
        den = lcm(*(q.denominator for q in f))
        return [q.numerator*(den//q.denominator) for q in f]
    def cond(w):
        dp = [[sum(w[v] for v in row) for row in bag] for bag in cover]
        for j in range(len(bags)-1,0,-1):
            i,s = pa[j],sep[j]; best = {}
            for a,val in zip(masks[j],dp[j]):
                k = a&s
                if k not in best or val>best[k]: best[k]=val
            for h,a in enumerate(masks[i]): dp[i][h] += best[a&s]
        return max(dp[0])
    w = integers(-res.ineqlin.marginals)
    assert min(w)>=0
    A,W = cond(w),sum(w)
    lo = Fraction(W,A)
    mu = integers(res.x)
    bal,cov = [0]*nr,[0]*nv
    for r,c,v in zip(er,ec,ev): bal[r] += v*mu[c]
    for r,c in zip(ur,uc): cov[r] += mu[c]
    hi = None if min(mu)<0 or any(bal) or min(cov)<=0 else Fraction(sum(mu[:off[1]]),min(cov))
    assert hi is None or lo<=hi
    return cond([1]*nv),lo,hi,((w,W,A) if 6*W>13*A else None)

history = Counter()
prices = Counter()
affected = checked = ng = 0
for rep,size in groups:
    if time.monotonic()-start>252: break
    nt,case = odd_factor(rep)
    checked += size; ng += 1
    history[nt,case is not None] += size
    if case:
        affected += size
        G,cut,ex = case
        if ex<=0: prices["density screen"]+=1
        else:
            un,lo,hi,win = price(G,cut)
            prices[un,str(lo),str(hi)]+=1
            if win:
                print("STRICT: gluing, cut, old-then-new integer weights, W, A:",
                      rep,cut,*win,flush=True)
                break
    if ng in (1,25,100,250,500):
        print("progress: groups, labeled gluings, odd-feasible gluings, seconds:",
              ng,checked,affected,round(time.monotonic()-start,1),flush=True)
print("groups checked / total:",ng,len(groups),"labeled gluings checked / total:",checked,len(near))
print("labeled gluings by (#tight cycles, legal odd-component factor exists):",sorted(history.items()))
print("one exact price per positive group (unit A, lower, upper):",dict(prices))
```
