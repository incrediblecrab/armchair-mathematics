```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, lcm
from random import Random
from time import monotonic

import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog
from scipy.sparse import block_diag, csc_matrix, hstack, vstack

start = monotonic()
rng = Random(260803)
cores = [nx.from_graph6_bytes(s) for s in (
    b"G]`H?c", b"OUOh?cH@?C_D_?O?_A??H", b"OUOh?cH@?C_E_?O?_@??H",
    b"OcP`_oG@GC?H?H?ES???E")]
core_max = []
for H in cores:
    cs = list(nx.find_cliques(nx.complement(H)))
    alpha = max(map(len, cs))
    assert 8*alpha == 3*len(H)
    core_max.append([frozenset(c) for c in cs if len(c) == alpha])

def cofacial(G, t):
    H = G.copy()
    H.add_edges_from((-1, v) for v in t)
    return nx.check_planarity(H)[0]

def gen(si):
    # Keep the entire tight core induced. Add one to three planar ears.
    H = cores[si]
    G = H.copy()
    for _ in range(rng.choice((1, 2, 2, 3, 3))):
        ports = [v for v in G if G.degree(v) == 2]
        ps = list(combinations(ports, 2))
        rng.shuffle(ps)
        for u, v in ps:
            if not cofacial(G, (u, v)):
                continue
            kmax = min(5, 25-len(G))
            if kmax < 1:
                return G
            k = rng.randint(1, kmax)
            if k == 1 and G.has_edge(u, v):
                k = 2 if kmax >= 2 else 0
            if k:
                nx.add_path(G, [u, *range(len(G), len(G)+k), v])
                break
        else:
            break
    return G

def rooted(G, t):
    order = list(t) + sorted(set(G)-set(t))
    rel = {v: i for i, v in enumerate(order)}
    H = nx.Graph()
    H.add_nodes_from(range(len(G)))
    H.add_edges_from((rel[u], rel[v]) for u, v in G.edges)
    return H, rel

def sat83(G):
    def var(v,c):
        return 1+8*v+c
    with Solver(name="g4") as s:
        for v in G:
            for C in combinations(range(8), 6):
                s.add_clause([var(v,c) for c in C])
        for u,v in G.edges:
            for c in range(8):
                s.add_clause([-var(u,c),-var(v,c)])
        u,v = next(iter(G.edges))
        for x,C in ((u,range(3)),(v,range(3,6))):
            for c in range(8):
                s.add_clause([var(x,c) if c in C else -var(x,c)])
        s.conf_budget(18000)
        if s.solve_limited() is not True:
            return False
        pos = set(i for i in s.get_model() if i>0)
        cols = [{c for c in range(8) if var(x,c) in pos} for x in G]
        assert min(map(len,cols))>=3 and all(not cols[u]&cols[v] for u,v in G.edges)
        return True

def local(G, core, maxima):
    # Equality on the core forces every sampled set to meet it in a maximum.
    # Given that maximum and the exact boundary mask, extend only the interior.
    sets = []
    masks = []
    for m in range(8):
        t = {i for i in range(3) if m>>i&1}
        if G.subgraph(t).number_of_edges():
            continue
        for C in maxima:
            if (C & {0,1,2}) != (t & core):
                continue
            fixed = C|t
            if any(G.has_edge(x,y) for x in t-core for y in C):
                continue
            free = set(G)-core-{0,1,2}-{y for x in fixed for y in G[x]}
            for d in (nx.find_cliques(nx.complement(G.subgraph(free))) if free else [()]):
                I = tuple(sorted(fixed|set(d)))
                assert all(not G.has_edge(x,y) for x,y in combinations(I,2))
                sets.append(I)
                masks.append(m)
    k = len(sets)
    inc = csc_matrix(([1]*sum(map(len,sets)), ([v for I in sets for v in I],
                     [j for j,I in enumerate(sets) for v in I])), shape=(len(G),k))
    mm = csc_matrix((np.ones(k),(masks,range(k))), shape=(8,k))
    return sets, masks, inc, mm

def integers(x):
    rs = [(int(i),Fraction(float(x[i])).limit_denominator(10**7))
          for i in np.flatnonzero(x>0)]
    d = lcm(*(r.denominator for _,r in rs))
    return [(i,r.numerator*(d//r.denominator)) for i,r in rs if r]

def histograms():
    # Integral eight-color boundary laws, used only to diversify the library.
    out = []
    for t,a,b,c in product(range(4), repeat=4):
        h = [0,3-t-a-b,3-t-a-c,a,3-t-b-c,b,c,t]
        h[0] = 8-sum(h)
        if min(h)>=0:
            out.append(h)
    return out

hists = histograms()
profiles = {}
sampled = Counter()
seen = set()
attempts = 0
while len(seen)<180 and attempts<1800 and monotonic()-start<85:
    attempts += 1
    si = rng.randrange(4)
    G = gen(si)
    ts = list(combinations((v for v in G if G.degree(v)==2),3))
    rng.shuffle(ts)
    for t in ts:
        if not cofacial(G,t):
            continue
        X,rel = rooted(G,t)
        code = nx.to_graph6_bytes(X,header=False).strip().decode()
        if code in seen:
            continue
        seen.add(code)
        if not sat83(X):
            sampled["SAT not certified"]+=1
            break
        core = {rel[v] for v in cores[si]}
        maxima = [{rel[v] for v in C} for C in core_max[si]]
        L = local(X,core,maxima)
        n = len(X)
        a = X.subgraph(range(3)).number_of_edges()
        b = 3+sum(d==3 for _,d in X.degree())
        sig = 0
        for ix,h in enumerate(hists):
            if any(h[m] and m not in L[1] for m in range(8)):
                continue
            sol = linprog(np.zeros(len(L[0])), A_ub=-L[2], b_ub=-3*np.ones(n),
                          A_eq=L[3], b_eq=h, method="highs-ds")
            if sol.success:
                sig |= 1<<ix
            else:
                assert sol.status==2, sol.message
        assert sig
        sampled[("pieces",si,a)]+=1
        # The signature is a selection heuristic, not used to certify any join.
        key = (si,a,sig)
        if key not in profiles or b>profiles[key][1]:
            profiles[key] = (sig.bit_count(),b,si,a,code,X,core,L)
        break

pool = sorted(profiles.values(),key=lambda z:(z[0],-z[1],z[4]))
lib = []
for a in range(3):
    lib.extend([z for z in pool if z[3]==a][:10])
print("attempts",attempts,"screened",len(seen),"signature classes",len(pool),
      "integral boundary laws probed",len(hists),"sampling",dict(sampled),flush=True)
for i,(count,b,si,a,code,X,C,L) in enumerate(lib):
    print("piece",i,"graph6",repr(code),"core",si,sorted(C),"terminal edges",a,
          "branch contribution",b,"boundary laws passed",count)

couplings = []
for p in permutations(range(3)):
    pairs = [(m,t) for m in range(8) for t in range(8)
             if not any((m>>i&1) and (t>>p[i]&1) for i in range(3))]
    cm = csc_matrix((-np.ones(54),([r for m,t in pairs for r in (m,t+8)],
                     np.repeat(range(27),2))),shape=(16,27))
    couplings.append((p,pairs,cm))

def full(G):
    return local(G,set(),[set()])

def joint(L,R,cm):
    n,k = L[2].shape[0],R[2].shape[0]
    nv = len(L[0])+len(R[0])
    ub = hstack([-block_diag((L[2],R[2])),csc_matrix((n+k,27))],format="csc")
    eq = hstack([block_diag((L[3],R[3])),cm],format="csc")
    return linprog(np.r_[np.zeros(nv),np.ones(27)], A_ub=ub,b_ub=-np.ones(n+k),
                   A_eq=eq,b_eq=np.zeros(16),method="highs-ds")

def upper(x,L,R,pairs):
    n,k = L[2].shape[0],R[2].shape[0]
    a,b = len(L[0]),len(R[0])
    mass,cover,total = [0]*16,[0]*(n+k),0
    for j,z in integers(x):
        if j<a+b:
            D,f,off,mo = (L,j,0,0) if j<a else (R,j-a,n,8)
            mass[mo+D[1][f]] += z
            for v in D[0][f]:
                cover[off+v]+=z
        else:
            m,t=pairs[j-a-b]
            mass[m]-=z
            mass[t+8]-=z
            total+=z
    if any(mass) or min(cover)<=0:
        return None
    return Fraction(total,min(cover))

def opt(D,w):
    out = [None]*8
    for I,m in zip(D[0],D[1]):
        z = sum(w[v] for v in I)
        out[m] = z if out[m] is None else max(out[m],z)
    return out

jobs = [(i,j) for i in range(len(lib)) for j in range(i,len(lib))]
jobs.sort(key=lambda ij:(lib[ij[0]][1]+lib[ij[1]][1]<=20,
                         lib[ij[0]][0]+lib[ij[1]][0],ij))
stats = Counter()
branch_hist = Counter()
for i,j in jobs:
    if monotonic()-start>265:
        break
    _,b,si,a,_,G,C,L=lib[i]
    _,e,sj,f,_,H,K,R=lib[j]
    for p,pairs,cm in couplings:
        sol = joint(L,R,cm)
        hi = upper(sol.x,L,R,pairs) if sol.success else None
        if hi != Fraction(8,3):
            LL,RR = full(G),full(H)
            sol = joint(LL,RR,cm)
            assert sol.success, sol.message
            hi = upper(sol.x,LL,RR,pairs)
            w = [0]*(len(G)+len(H))
            for ix,z in integers(-sol.ineqlin.marginals):
                w[ix]=z
            d=gcd(*w)
            assert d>0
            w=[z//d for z in w]
            A,B=opt(LL,w[:len(G)]),opt(RR,w[len(G):])
            M=max(A[m]+B[t] for m,t in pairs if A[m] is not None and B[t] is not None)
            if 8*M<3*sum(w):
                J=nx.disjoint_union(G,H)
                J.add_edges_from((v,len(G)+p[v]) for v in range(3))
                assert nx.check_planarity(J)[0] and max(dict(J.degree()).values())==3
                assert not any(nx.triangles(J).values()) and nx.number_of_selfloops(J)==0
                print("COUNTEREXAMPLE",i,j,p,"edges",sorted(J.edges()),"w",w,
                      "exact mask maxima",A,B,"M,W,D",M,sum(w),3*sum(w)-8*M,flush=True)
                raise SystemExit
        if hi!=Fraction(8,3):
            stats["unresolved"]+=1
            print("unresolved",i,j,p,str(hi))
            continue
        stats["exact chi=8/3"]+=1
        stats["beyond 20 branches"]+=int(b+e>20)
        stats["adjacent terminals on at least one side"]+=int(bool(a or f))
        stats["adjacent terminals on both sides"]+=int(bool(a and f))
        branch_hist[b+e]+=1
print("scheduled",6*len(jobs),"results",dict(stats),"branches",dict(sorted(branch_hist.items())),
      "elapsed",round(monotonic()-start,1))
```
