```python
from fractions import Fraction as F
from collections import Counter
from math import lcm, gcd
from functools import reduce
from itertools import combinations
from time import monotonic
import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = monotonic()
P = nx.cycle_graph(5)
for path in [(4,5,6,0), (6,7,8,1), (8,9,10,2)]:
    nx.add_path(P,path)
five = (3,5,7,9,10)
C = P.copy()
nx.add_cycle(C,range(11,16))
C.add_edges_from(zip(range(11,16),five))
assert nx.node_connectivity(C) == 3
ok, emb = nx.check_planarity(C)
assert ok

def dihedral(p):
    for seq in (p,p[::-1]):
        for j in range(4):
            yield seq[j:]+seq[:j]

def deleted(u,v):
    H = C.copy()
    H.remove_nodes_from((u,v))
    return H

jobs = []
for ports in dihedral((3,5,13,15)):
    jobs.append(("C-11,12",deleted(11,12),ports))
for k in range(5):
    for ports in dihedral(five[:k]+five[k+1:]):
        jobs.append(("P omit "+str(five[k]),P,ports))

autos = list(nx.algorithms.isomorphism.GraphMatcher(C,C).isomorphisms_iter())
def edgeorbit(u,v):
    return {tuple(sorted((f[u],f[v]))) for f in autos}
seen = edgeorbit(11,12)
for u,v in sorted(tuple(sorted(e)) for e in C.edges):
    if (u,v) in seen:
        continue
    seen.update(edgeorbit(u,v))
    def after(a,b):
        ns = list(emb.neighbors_cw_order(a))
        j = ns.index(b)
        return tuple(ns[j+1:] + ns[:j])
    p = after(u,v)+after(v,u)
    for ports in dihedral(p):
        jobs.append((f"C-{u},{v}",deleted(u,v),ports))

def rot7(b):
    return ((b<<1)&127) | (b>>6)
rims = [a for a in range(128) if not a&rot7(a)]
old = []
for b in range(128):
    z = b
    for _ in range(6):
        z = rot7(z)
        if z < b:
            break
    else:
        a = max((a for a in rims if not a&b),key=int.bit_count)
        old.append((a,b,tuple(2*((b>>i)&1)+((b>>((i+1)%7))&1) for i in range(7))))
assert len(old)==20

def test(H,ports):
    labels = sorted(H)
    idx = {v:j for j,v in enumerate(labels)}
    d = len(H)+2
    n = 7*d
    a,b,c,e = (2+idx[v] for v in ports)
    G = nx.Graph()
    G.add_nodes_from(range(n))
    for i in range(7):
        x,y = i*d, ((i+1)%7)*d
        G.add_edges_from((x+2+idx[u],x+2+idx[v]) for u,v in H.edges)
        # Crossing i is D_{i-1} intersect D_i, where D_i = b_i b_{i+2}.
        G.add_edges_from([(x,y),(x,x+1),(x+1,x+a),(y+1,x+b),(x+c,y+e)])
    assert nx.check_planarity(G)[0] and nx.is_connected(G)
    assert max(dict(G.degree()).values())==3 and not any(nx.triangles(G).values())
    assert G.number_of_edges()==7*(H.number_of_edges()+5)
    assert G.subgraph([i*d+1 for i in range(7)]).number_of_edges()==0

    subsets = [0]
    for v in labels:
        adj = sum(1<<idx[u] for u in H[v])
        subsets += [m|(1<<idx[v]) for m in subsets if not m&adj]
    groups = [[] for _ in range(16)]
    for m in subsets:
        k = sum(((m>>idx[v])&1)<<j for j,v in enumerate(ports))
        groups[k].append(m)

    orbit = [sum(1<<(i*d+j) for i in range(7)) for j in range(d)]
    def counts(m):
        return tuple((m&o).bit_count() for o in orbit)
    def independent(m):
        return all(not ((m>>u)&(m>>v)&1) for u,v in G.edges)
    def oracle(w):
        scores = {0:0}
        for m in subsets[1:]:
            j = m.bit_length()-1
            scores[m] = scores[m^(1<<j)]+w[2+j]
        best = [max(((scores[m],m) for m in g),default=None) for g in groups]
        T = {}
        for pair in range(4):
            left,right = divmod(pair,2)
            for prev in (0,1):
                for out in (0,1):
                    ban = left | (right<<1) | (prev<<3)
                    T[pair,prev,out] = max((entry for k,entry in enumerate(best)
                                             if entry is not None and not k&ban and
                                             ((k>>2)&1)==out),default=None)
        result = []
        for rim,inner,pairs in old:
            fixed = sum((((rim>>i)&1)+2*((inner>>i)&1))<<(i*d) for i in range(7))
            initial = w[0]*rim.bit_count()+w[1]*inner.bit_count()
            opt = None
            for closing in (0,1):
                dp = [None,None]
                dp[closing] = (initial,fixed)
                for i,pair in enumerate(pairs):
                    nxt = [None,None]
                    for prev,entry in enumerate(dp):
                        if entry is None:
                            continue
                        for out in (0,1):
                            ext = T[pair,prev,out]
                            if ext is not None:
                                val = entry[0]+ext[0]
                                if nxt[out] is None or val>nxt[out][0]:
                                    nxt[out] = (val,entry[1] | (ext[1]<<(i*d+2)))
                    dp = nxt
                if dp[closing] is not None and (opt is None or dp[closing][0]>opt[0]):
                    opt = dp[closing]
            result.append(opt)
        return result

    columns = {}
    def add(m):
        columns.setdefault(counts(m),m)
    for j in range(d):
        add(orbit[j] if j else sum(1<<(i*d) for i in (0,2,4)))
    unit = oracle([1]*d)
    alpha = max(v for v,m in unit)
    for _,m in unit:
        add(m)
    supported = max(v for v,m in oracle([1,1]+[0]*(d-2)))
    assert supported==7
    for it in range(160):
        rows = list(columns)
        sol = linprog([-7]*d,A_ub=np.asarray(rows),b_ub=np.ones(len(rows)),method="highs-ds")
        assert sol.success, sol.message
        y = [F(float(t)).limit_denominator(10**6) for t in sol.x]
        den = lcm(*(v.denominator for v in y))
        w = [int(v*den) for v in y]
        assert min(w)>=0 and max(w)>0
        opts = oracle(w)
        A = max(v for v,m in opts)
        if A>den:
            oldlen = len(columns)
            for val,m in opts:
                if val>den:
                    add(m)
            assert len(columns)>oldlen, ("dual reconstruction",y)
            continue
        mass = [(row,F(float(-val)).limit_denominator(10**6))
                for row,val in zip(rows,sol.ineqlin.marginals) if val < -1e-9]
        assert all(t>0 and independent(columns[row]) for row,t in mass)
        assert all(sum(t*row[j] for row,t in mass)>=7 for j in range(d))
        q = sum(t for row,t in mass)
        g = reduce(gcd,w)
        w,A = [v//g for v in w],A//g
        W = 7*sum(w)
        assert q==F(W,A)
        assert all(independent(m) and sum(k*h for k,h in zip(counts(m),w))==v//g
                   for v,m in opts)
        law = [(hex(columns[row]),str(t/q)) for row,t in mass]
        return alpha,q,(w,W,A),law
    raise RuntimeError("iteration limit")

print("primary assignments 48; total including secondary",len(jobs),flush=True)
stats = {}
representatives = {}
cache = {}
for num,(name,H,p) in enumerate(jobs,1):
    if num>48 and monotonic()-start>245:
        print("secondary time cutoff before",name,p,flush=True)
        break
    # Reflecting the whole heptagon swaps the two inner rays and the two seams.
    refl = (p[1],p[0],p[3],p[2])
    if (name,refl) in cache:
        alpha,q = cache[name,refl]
    else:
        alpha,q,dual,law = test(H,p)
        key = (len(H),q)
        if key not in representatives or len(law)<len(representatives[key][-1]):
            representatives[key] = (name,p,alpha,dual,law)
        if q>F(8,3):
            print("STRICT WITNESS",name,p,"local order rim,inner,sorted patch",
                  sorted(H),dual,flush=True)
    cache[name,p] = alpha,q
    stats.setdefault(name,Counter())[alpha,str(q)] += 1
    if num%8==0:
        print(name,dict(stats[name]),flush=True)
for key,(name,p,alpha,dual,law) in sorted(representatives.items()):
    print("sample",key,name,p,"alpha",alpha,"(weights,W,A)",dual,
          "rotated-set mixture (hex cell-packed set, probability)",law)
print("completed",sum(map(lambda s:sum(s.values()),stats.values())),"assignments")
```
