```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
from collections import Counter
from fractions import Fraction as F
from math import lcm, prod
import time
import numpy as np
import networkx as nx
from scipy.optimize import linprog

def seeds():
    level = [((), nx.cycle_graph(5))]
    for t in range(1, 5):
        nxt = []
        for seq, G in level:
            n = len(G)
            for v in sorted(G):
                if G.degree(v) != 2:
                    continue
                x, y = G[v]
                H = G.copy()
                H.add_edges_from([(v,n),(n,n+1),(n+1,n+2),(n+2,x),(n+2,y)])
                if not any(nx.is_isomorphic(H,J) for _,J in nxt):
                    nxt.append((seq+(v,), H))
        level = nxt
        if t >= 2:
            yield from level

def edge(u,v):
    return min(u,v), max(u,v)

def indices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def census(G):
    P, idx = [], {}
    for u in sorted(G):
        if G.degree(u) == 2:
            continue
        for v in sorted(G[u]):
            if edge(u,v) in idx:
                continue
            p = [u,v]
            while G.degree(p[-1]) == 2:
                p.append(next(x for x in G[p[-1]] if x != p[-2]))
            for a,b in zip(p,p[1:]):
                idx[edge(a,b)] = len(P)
            P.append(p)
    assert len(idx) == G.number_of_edges()
    cycles = set()
    def dfs(p,m):
        for v in G[p[-1]]:
            h = m | (1 << idx[edge(p[-1],v)])
            if v == p[0] and len(p) >= 3 and p[1] < p[-1]:
                cycles.add((len(p),h))
            elif len(p) < 6 and v > p[0] and v not in p:
                dfs(p+[v],h)
    for u in G:
        dfs([u],0)
    pent = sorted(m for length,m in cycles if length == 5)
    trans, processed = {0}, []
    for c in pent:
        processed.append(c)
        nxt = {s for s in trans if s&c}
        for s in trans:
            if s&c:
                continue
            for i in indices(c):
                h = s | (1<<i)
                if all(any((h&d) == (1<<j) for d in processed) for j in indices(s)):
                    nxt.add(h)
        trans = nxt
    actions = {tuple(idx[edge(f[p[0]],f[p[1]])] for p in P)
               for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()}
    seen = set()
    for s in sorted(trans,key=lambda h:(h.bit_count(),h)):
        if s in seen:
            continue
        ix = list(indices(s))
        orbit = {sum(1<<a[i] for i in ix) for a in actions}
        assert orbit <= trans
        seen.update(orbit)
        raw = len(orbit)*prod(len(P[i])-1 for i in ix)
        if any(length+2*(s&m).bit_count() < 7 for length,m in cycles):
            yield s,raw,[edge(*P[i][:2]) for i in ix]

def scaled(vals):
    q = [F(float(x)).limit_denominator(1000000) for x in vals]
    d = lcm(*(x.denominator for x in q))
    return [int(x*d) for x in q],d

def exact(G, E, tree):
    n = len(G)
    old = {edge(u,v) for u,v in G.edges} - set(E)
    bags = list(tree)
    bagmask = [sum(1<<u for u in b) for b in bags]
    owners, states = [], []
    for i,b in enumerate(bags):
        forbidden = [(1<<u)|(1<<v) for u,v in old if u in b and v in b]
        a = sorted(b)
        for k in range(1<<len(a)):
            h = sum(1<<a[j] for j in indices(k))
            if not any(h&f == f for f in forbidden):
                owners.append(i)
                states.append(h)
    owner, state = np.array(owners), np.array(states)
    c = (owner == 0).astype(int)
    eq = []
    for b,d in tree.edges:
        i,j = bags.index(b),bags.index(d)
        sep = bagmask[i]&bagmask[j]
        h = sep
        while True:
            eq.append(((state&sep)==h)*((owner==i).astype(int)-(owner==j).astype(int)))
            if not h:
                break
            h = (h-1)&sep
    T = np.array(eq,dtype=int).reshape((-1,len(c)))
    U = []
    for v in range(n):
        i = next(i for i,b in enumerate(bags) if v in b)
        U.append((owner==i)&((state&(1<<v))!=0))
    for u,v in E:
        i = next(i for i,b in enumerate(bags) if u in b and v in b)
        f = (1<<u)|(1<<v)
        U.append((owner==i)&((state&f)!=f))
    # Each stretched edge needs two disjoint internal color classes.
    # After trimming old vertices to demand 1, each permitted palette has
    # size >=1, and their union (colors not on both ends) must have size >=2.
    U = np.array(U,dtype=int)
    target = np.array([1]*n+[2]*len(E))
    r = linprog(c,A_ub=-U,b_ub=-target,A_eq=T,b_eq=np.zeros(len(T)),method="highs-ds")
    assert r.success, r.message
    z,d = scaled(r.x)
    Z = np.array(z,dtype=object)
    assert min(z)>=0 and all(T@Z==0) and all(U@Z >= target.astype(object)*d)
    hi = F(int(c@Z),d)
    assert hi >= 2
    # Integer local state counts glue along the tree by matching equal
    # separator states, giving an actual coloring, not a local relaxation.
    w0,_ = scaled(-r.ineqlin.marginals)
    w = w0[:n] + [x for x in w0[n:] for _ in range(2)]
    assert min(w)>=0
    adj = [0]*n
    for u,v in old:
        adj[u] |= 1<<v
        adj[v] |= 1<<u
    pairs = [((1<<u)|(1<<v), w[n+2*i]) for i,(u,v) in enumerate(E)]
    def mwis(rem,taken,value):
        if not rem:
            return value + sum(p for f,p in pairs if taken&f != f)
        b = rem & -rem
        i = b.bit_length()-1
        return max(mwis(rem^b,taken,value),mwis((rem^b)&~adj[i],taken|b,value+w[i]))
    M = mwis((1<<n)-1,0,0)
    lo = F(sum(w),M)
    assert lo == hi, (lo,hi,E)
    return lo,w,M

start = time.monotonic()
for seq,G in seeds():
    t = len(seq)
    assert nx.check_planarity(G)[0]
    tw,tree = nx.approximation.treewidth_min_fill_in(G)
    hist, best, orbits = {}, {}, Counter()
    for s,raw,E in census(G):
        j = len(E)
        value,w,M = exact(G,E,tree)
        hist.setdefault(j,Counter())[value] += raw
        orbits[j] += 1
        if j not in best or value > best[j][0]:
            best[j] = value,E,w,M
        if 2*sum(w)>5*M:
            print("CROSSING",seq,E,w,"sum",sum(w),"M",M,flush=True)
            raise SystemExit
    for j in sorted(hist):
        value,E,w,M = best[j]
        print("seq",seq,"size",j,"orbits",orbits[j],
              "uniform",str(F(len(G)+2*j,2+t+j)),
              "exact",{str(v):cnt for v,cnt in sorted(hist[j].items())},
              "best edges",E,"weights",w,"M",M,flush=True)
    print("elapsed",round(time.monotonic()-start,1),flush=True)
```
