```python
import os, tempfile, pathlib, sys
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
work = pathlib.Path(tempfile.mkdtemp(prefix="pentagonal-"))
source = r'''
import itertools, math
from collections import Counter
from fractions import Fraction as F
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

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
                H.add_edges_from([(v,n), (n,n+1), (n+1,n+2), (n+2,x), (n+2,y)])
                if not any(nx.is_isomorphic(H,J) for _,J in nxt):
                    nxt.append((seq+(v,), H))
        level = nxt
        if t >= 2:
            yield from level

def edge(u,v):
    return min(u,v), max(u,v)

def bits(s):
    while s:
        b = s & -s
        yield b
        s ^= b

def census(G):
    # A cycle using any edge of a degree-two chain uses the entire chain.
    seen, P = set(), []
    for u in sorted(G):
        if G.degree(u) == 2:
            continue
        for v in sorted(G[u]):
            if edge(u,v) in seen:
                continue
            p = [u,v]
            while G.degree(p[-1]) == 2:
                p.append(next(x for x in G[p[-1]] if x != p[-2]))
            seen.update(edge(x,y) for x,y in zip(p,p[1:]))
            P.append(tuple(p))
    assert seen == {edge(x,y) for x,y in G.edges}
    idx = {edge(x,y):i for i,p in enumerate(P) for x,y in zip(p,p[1:])}
    cycles = set()
    def dfs(path, mask):
        for v in G[path[-1]]:
            m = mask | (1 << idx[edge(path[-1],v)])
            if v == path[0] and len(path) >= 3 and path[1] < path[-1]:
                cycles.add((len(path),m))
            elif len(path) < 6 and v > path[0] and v not in path:
                dfs(path+[v],m)
    for u in G:
        dfs([u],0)
    assert min(l for l,m in cycles) >= 4
    pent = sorted((m for l,m in cycles if l == 5), key=lambda m:(m.bit_count(),m))
    trans = {0}
    processed = []
    for m in pent:
        processed.append(m)
        new = {s for s in trans if s&m}
        for s in trans:
            if not s&m:
                for b in bits(m):
                    h = s|b
                    if all(any(h&c == a for c in processed) for a in bits(s)):
                        new.add(h)
        trans = new
    # Degree-two chain positions give isomorphic repaired graphs. Also
    # quotient by seed automorphisms, but count all actual edge transversals.
    actions = set()
    for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter():
        actions.add(tuple(1 << idx[edge(f[p[0]],f[p[1]])] for p in P))
    seen = set()
    reps, totals, short = [], Counter(), Counter()
    for s in sorted(trans, key=lambda s:(s.bit_count(),s)):
        if s in seen:
            continue
        ix = [b.bit_length()-1 for b in bits(s)]
        orbit = {sum(a[i] for i in ix) for a in actions}
        assert orbit <= trans
        seen.update(orbit)
        raw = len(orbit)*math.prod(len(P[i])-1 for i in ix)
        totals[len(ix)] += raw
        if any(l+2*(s&m).bit_count() < 7 for l,m in cycles):
            short[len(ix)] += raw
            reps.append((s,raw))
    return P, reps, totals, short, len(pent)

def repair(G,P,s):
    H = G.copy()
    E = [edge(*P[b.bit_length()-1][:2]) for b in bits(s)]
    for u,v in E:
        p = len(H)
        H.remove_edge(u,v)
        H.add_edges_from([(u,p),(p,p+1),(p+1,v)])
    return H,E

def oracle(G,E,w):
    n = len(G)
    A = [sum(1<<j for j in G[i]) for i in range(n)]
    for u,v in E:
        A[u] ^= 1<<v
        A[v] ^= 1<<u
    pairs = [(1<<u,1<<v,w[n+2*i],w[n+2*i+1]) for i,(u,v) in enumerate(E)]
    def visit(rem,taken,value):
        if not rem:
            return value + sum(max(0 if taken&u else x, 0 if taken&v else y)
                               for u,v,x,y in pairs)
        b = rem & -rem
        i = b.bit_length()-1
        return max(visit(rem^b,taken,value),
                   visit((rem^b)&~A[i],taken|b,value+w[i]))
    return visit((1<<n)-1,0,0)

def integers(values):
    q = [F(float(x)).limit_denominator(100000) for x in values]
    d = math.lcm(*(x.denominator for x in q))
    return [int(x*d) for x in q]

def exact_fc(G,P,s):
    H,E = repair(G,P,s)
    sets = list(nx.find_cliques(nx.complement(H)))
    ii = [i for i,I in enumerate(sets) for _ in I]
    jj = [v for I in sets for v in I]
    A = csr_matrix((np.ones(len(ii)),(ii,jj)),shape=(len(sets),len(H)))
    r = linprog(-np.ones(len(H)),A_ub=A,b_ub=np.ones(len(sets)),method="highs-ds")
    assert r.success, r.message
    w = integers(r.x)
    M = oracle(G,E,w)
    assert M == max(sum(w[v] for v in I) for I in sets) and min(w) >= 0
    z = integers(-r.ineqlin.marginals)
    assert min(z) >= 0
    cover = [0]*len(H)
    for c,I in zip(z,sets):
        if c:
            for v in I:
                cover[v] += c
    lo, hi = F(sum(w),M), F(sum(z),min(cover))
    assert lo <= hi
    return lo,hi,E,w,M
'''
(work/"pent.py").write_text(source)
sys.path.insert(0,str(work))
from pent import *
import pickle, time
print("WORK",work,flush=True)
cases = []
for seq,G in seeds():
    P,reps,tot,short,n5 = census(G)
    cases.append((seq,G,P,reps))
    print("seed",seq,"5-cycles",n5,"all minimal transversals",sorted(tot.items()),
          "girth<7",sorted(short.items()),"retained chain orbits",
          sorted(Counter(s.bit_count() for s,_ in reps).items()),flush=True)
with (work/"cases.pkl").open("wb") as f:
    pickle.dump(cases,f)
start = time.monotonic()
done = {}
for seq,G,P,reps in cases:
    hist = Counter()
    best = None
    for s,raw in reps:
        if s.bit_count() != len(seq)+1 or time.monotonic()-start > 120:
            continue
        lo,hi,E,w,M = exact_fc(G,P,s)
        done[seq,s] = lo,hi
        hist[str(lo) if lo == hi else f"[{lo},{hi}]"] += raw
        if best is None or lo > best[0]:
            best = (lo,E,w,M)
        if 2*sum(w)>5*M:
            print("CROSSING",seq,E,w,M,flush=True)
    print("minimum tier",seq,dict(hist),"best",best,flush=True)
with (work/"done.pkl").open("wb") as f:
    pickle.dump(done,f)
```
