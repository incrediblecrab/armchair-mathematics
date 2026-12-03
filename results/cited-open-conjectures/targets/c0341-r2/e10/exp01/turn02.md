```python
from pathlib import Path
out = Path("/tmp/three_block_repair_3dlrfj6m")
assert out.is_dir()
(out/"ringlib.py").write_text(r'''
import itertools as it
from collections import Counter, defaultdict, deque
from functools import lru_cache
import random
from pathlib import Path
import numpy as np
import networkx as nx
from pysat.formula import WCNF, IDPool
from pysat.card import CardEnc
from pysat.examples.rc2 import RC2

out = Path(__file__).parent
pairs = list(it.combinations(range(4),2))

@lru_cache(None)
def block(k,t):
    q = 2*k+1
    n = q*(t+1)+2
    g = nx.cycle_graph(n)
    for i in range(1,t+1):
        for x in (-i,1-i):
            g.add_edge(x%n,(x+q*i+1)%n)
    return g

def parity(g,L):
    n = len(g)
    a = np.full((n,n,2),L,dtype=np.uint8)
    for v in g:
        a[v,v,0] = 0
        queue = deque([(v,0,0)])
        while queue:
            u,p,d = queue.popleft()
            if d+1 >= L: continue
            for z in g[u]:
                if a[v,z,p^1] == L:
                    a[v,z,p^1] = d+1
                    queue.append((z,p^1,d+1))
    return a

@lru_cache(None)
def triplelist(k):
    rows = np.load(out/f"pairs{k}.npy").astype(int)
    P = sorted(set(rows[:,0].tolist()))
    return [(int(a),int(b),c) for a,b,h in rows for c in P if not int(h)&c]

@lru_cache(None)
def alpha_engine(k,t):
    g = block(k,t)
    nb = [sum(1<<u for u in g[v]) for v in g]
    @lru_cache(None)
    def f(s):
        if not s: return 0
        b = s & -s
        return max(f(s^b),1+f((s^b)&~nb[b.bit_length()-1]))
    @lru_cache(None)
    def tab(term):
        ans = []
        free = ((1<<len(g))-1) ^ sum(1<<v for v in term)
        for z in range(16):
            used = forbidden = 0
            for j,v in enumerate(term):
                if z>>j&1:
                    used |= 1<<v
                    forbidden |= nb[v]
            ans.append(-100 if used&forbidden else used.bit_count()+f(free&~forbidden))
        return tuple(ans)
    return tab

traces = [(x+4*y,y+4*z,z+4*x) for x,y,z in it.product(range(4),repeat=3)]

def ring(k,config):
    g = nx.Graph()
    tabs = []
    for i,(t,term) in enumerate(config):
        term = tuple(map(int,term))
        h = block(k,t)
        mp = {v:6+40*i+v for v in h}
        mp.update(zip(term,(2*i,2*i+1,2*((i+1)%3),2*((i+1)%3)+1)))
        assert len(set(mp.values())) == len(h)
        g.add_edges_from((mp[u],mp[v]) for u,v in h.edges())
        tabs.append(alpha_engine(k,t)(term))
    totals = [sum(tabs[i][s[i]] for i in range(3)) if
              all(tabs[i][s[i]]>=0 for i in range(3)) else -1 for s in traces]
    return g,totals

def shortcycles(g,L):
    seen = set()
    for a in range(6):
        def walk(v,path):
            for u in g[v]:
                if u==a and len(path)>=3 and len(path)%2:
                    seq = path if path[1]<path[-1] else (a,)+path[:0:-1]
                    seen.add(seq)
                elif u>a and u not in path and len(path)+1<L:
                    walk(u,path+(u,))
        walk(a,(a,))
    return sorted(seen,key=lambda x:(len(x),x))

def repair(k,g):
    L = 2*k+3
    cs = shortcycles(g,L)
    demands = [(tuple(tuple(sorted((v,c[i-1]))) for i,v in enumerate(c)),(L-len(c))//2) for c in cs]
    es = sorted({e for ds,h in demands for e in ds})
    if not es: return 0,[],cs
    W = WCNF()
    ids = IDPool()
    for u,v in es:
        for j in range(k):
            lit = ids.id((u,v,j))
            W.append([-lit],weight=1+int(v<6))
            if j: W.append([-lit,ids.id((u,v,j-1))])
    for ds,h in demands:
        lits = [ids.id((*e,j)) for e in ds for j in range(k)]
        for cl in CardEnc.atleast(lits,bound=h,vpool=ids).clauses: W.append(cl)
    with RC2(W) as opt:
        model = set(opt.compute())
        C = int(opt.cost)
    vec = [(u,v,sum(ids.id((u,v,j)) in model for j in range(k))) for u,v in es]
    vec = [e for e in vec if e[2]]
    assert C==sum(r*(1+int(v<6)) for u,v,r in vec)
    rd = {(u,v):r for u,v,r in vec}
    assert all(sum(rd.get(e,0) for e in ds)>=h for ds,h in demands)
    return C,vec,cs
''')
import sys
sys.path.insert(0,str(out))
from ringlib import *

for k in (2,3):
    triples = triplelist(k)
    P = set(a for a,b,c in triples)
    common = dict.fromkeys(P,65535)
    groups = defaultdict(list)
    geom = defaultdict(set)
    for t in range(1,5):
        h = block(k,t)
        L = 2*k+3
        dist = parity(h,L)
        assert all(dist[v,v,1]==L for v in h)
        A = np.load(out/f"k{k}t{t}.npz")
        sel = np.array([int(p) in P for p in A["masks"]])
        terms = A["terms"][sel]
        masks = A["masks"][sel]
        b = k*(t+1)+1
        table = alpha_engine(k,t)
        dd = np.array([dist[terms[:,i],terms[:,j]] for i,j in pairs]).transpose(1,0,2).reshape(-1,12)
        rt = {}
        near = []
        for term,p,d in zip(terms.tolist(),masks.tolist(),dd):
            s = tuple(sorted(term))
            perm = tuple(s.index(v) for v in term)
            if perm not in rt:
                rt[perm] = [sum(((m>>j)&1)<<i for j,i in enumerate(perm)) for m in range(16)]
            tab = table(s)
            nm = sum(1<<j for j,z in enumerate(rt[perm]) if tab[z]>=b-1)
            assert p == sum(1<<j for j,z in enumerate(rt[perm]) if tab[z]==b)
            common[p] &= nm
            near.append(nm)
            groups[p].append((t,tuple(term)))
            geom[p].add(bytes(d))
        np.savez_compressed(out/f"active{k}_{t}.npz",terms=terms,masks=masks,d=dd,
                            near=np.array(near,dtype=np.uint16))
    def oneoff(a,b,c):
        for i,j,h in traces:
            x,y,z = a>>i&1,b>>j&1,c>>h&1
            if ((x and y and common[c]>>h&1) or (y and z and common[a]>>i&1)
                or (z and x and common[b]>>j&1)): return True
        return False
    unresolved = [p for p in triples if not oneoff(*p)]
    print("k, empty triples, not universally certified delta=1, active tuples, metric profiles:",
          k,len(triples),len(unresolved),sum(map(len,groups.values())),sum(map(len,geom.values())),flush=True)
    np.save(out/f"unresolved{k}.npy",np.array(unresolved,dtype=np.uint16).reshape(-1,3))
    rng = random.Random(6500+k)
    best = None
    hist = Counter()
    seen = 0
    for attempt in range(3000):
        profiles = rng.choice(triples)
        conf = [rng.choice(groups[p]) for p in profiles]
        g,tot = ring(k,conf)
        if not nx.check_planarity(g)[0]: continue
        d = sum(k*(t+1)+1 for t,term in conf)-max(tot)
        C,vec,cs = repair(k,g)
        score = (2*k+1)*d-3-C
        hist[d,C] += 1
        if best is None or score>best[0]:
            best = (score,conf,profiles,max(tot),C,vec,Counter(map(len,cs)),tot)
        seen += 1
        if score>0 or seen==60: break
    print("sample attempts, planar, (delta,C) histogram:",attempt+1,seen,sorted(hist.items()))
    print("highest score example (score, terminals, profiles, M0, C, repair, cycle lengths, trace totals):",
          best,flush=True)
```
