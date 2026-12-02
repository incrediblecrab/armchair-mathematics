```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import itertools as it
import math
import random
import time
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache

import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = time.monotonic()
rng = random.Random(386311)
periods = (2, 3, 5, 7, 9, 11)
target = F(3, 8)
bank = defaultdict(list)
seen = set()

def add_patch(tag, G, ports):
    if len(ports) != 4 or len(set(ports)) != 4 or not nx.is_connected(G):
        return
    order = sorted(G)
    idx = {v: i for i, v in enumerate(order)}
    H = nx.relabel_nodes(G, idx, copy=True)
    ports = tuple(sorted(idx[v] for v in ports))
    n = len(H)
    edges = tuple(sorted(tuple(sorted(e)) for e in H.edges))
    key = (n, edges, ports)
    if key in seen:
        return
    seen.add(key)
    if max(dict(H.degree()).values()) > 3 or max(H.degree(v) for v in ports) > 2:
        return
    if any(nx.triangles(H).values()):
        return
    # The patch is connected off the wheel; the only wheel face touching
    # all four rim vertices is the quadrilateral. This tests the disk order.
    presentations = []
    a = ports[0]
    for b, c, d in it.permutations(ports[1:]):
        if b > d:
            continue
        rim = (a, b, c, d)
        T = H.copy()
        for i in range(4):
            T.add_edges_from(((n+i, rim[i]), (n+i, n+(i+1)%4), (n+i, n+4)))
        if nx.check_planarity(T)[0]:
            presentations.extend(((a,b,d,c), (b,c,a,d)))
    if not presentations:
        return
    adj = [sum(1 << v for v in H[u]) for u in range(n)]
    @lru_cache(None)
    def alpha(S):
        if not S:
            return 0
        bit = S & -S
        return max(alpha(S ^ bit), 1 + alpha((S ^ bit) & ~adj[bit.bit_length()-1]))
    ratio = F(alpha((1 << n)-1), n)
    for p in presentations:
        Q = H.copy()
        Q.add_edges_from(zip(p[:2], p[2:]))
        triangles = sum(nx.triangles(Q).values()) // 3
        bank[tag].append((ratio, -triangles, rng.random(), n, edges, p))

# Sharp induced subgraph, with four accessible ports on an ear.
sharp = nx.Graph([(0,2),(0,3),(1,2),(1,3),(0,4),(4,5),(5,1),(2,6),(6,7),(7,3)])
for length in (4, 6, 8):
    H = sharp.copy()
    nx.add_path(H, [4, *range(8, 8+length), 5])
    if length > 4:
        H.add_edge(8, 8+length-1)
    for ports in it.combinations([u for u in range(8, 8+length) if H.degree(u)==2], 4):
        add_patch("sharp-ear", H, ports)

# Four-poles obtained by two edge cuts or by an adjacent vertex-pair cut.
for name, G in [
    ("cube", nx.cubical_graph()), ("dodec", nx.dodecahedral_graph()),
    *[(f"prism{m}", nx.circular_ladder_graph(m)) for m in (5,6,7,8,9)]
]:
    base_edges = list(G.edges)
    for a,b in base_edges[:3]:
        H = G.copy()
        H.remove_nodes_from((a,b))
        add_patch(name, H, [v for v in H if H.degree(v)==2])
        for c,d in base_edges:
            if len({a,b,c,d}) != 4:
                continue
            H = G.copy()
            H.remove_edges_from(((a,b),(c,d)))
            add_patch(name, H, (a,b,c,d))

# Hamiltonian patches: an even cycle plus a matching missing four ports.
for n in (6,8,10,12,14,16,18):
    tag = f"ham{n}"
    for attempt in range(1600):
        v = list(range(n))
        rng.shuffle(v)
        chords = list(zip(v[4::2], v[5::2]))
        if any(min((a-b)%n,(b-a)%n) < 3 for a,b in chords):
            continue
        H = nx.cycle_graph(n)
        H.add_edges_from(chords)
        add_patch(tag, H, v[:4])
        if len(bank[tag]) >= 50:
            break

class Transfer:
    def __init__(self, n, edges, ports):
        self.n, self.edges, self.ports = n, edges, ports
        adj = [0]*n
        for u,v in edges:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        masks = [0]
        for v in range(n):
            masks += [s | (1 << v) for s in masks if not (s & adj[v])]
        self.masks = masks
        self.B = np.array([[(s >> v) & 1 for v in range(n)] for s in masks], dtype=np.int64)
        def pair(s, a, b):
            return ((s >> a) & 1) | (((s >> b) & 1) << 1)
        a,b,c,d = ports
        self.L = np.array([pair(s,a,b) for s in masks])
        self.R = np.array([pair(s,c,d) for s in masks])
        self.groups = [[np.flatnonzero(((self.L & x)==0) & (self.R==y))
                        for y in range(4)] for x in range(4)]
        self.index = {s:i for i,s in enumerate(masks)}

    def oracle(self, w, k):
        # A boundary value is the right-port mask of the preceding copy.
        dtype = np.int64 if k*sum(w) < (1 << 60) else object
        vals = self.B @ np.array(w, dtype=dtype)
        trans = [[] for _ in range(4)]
        for x in range(4):
            for y,ids in enumerate(self.groups[x]):
                if len(ids):
                    i = int(ids[np.argmax(vals[ids])])
                    trans[x].append((y, int(vals[i]), i))
        best, word = -1, None
        for root in range(4):
            dp = {root:(0,())}
            for _ in range(k):
                nxt = {}
                for x,(s,seq) in dp.items():
                    for y,t,i in trans[x]:
                        if y not in nxt or s+t > nxt[y][0]:
                            nxt[y] = (s+t, seq+(i,))
                dp = nxt
            if root in dp and dp[root][0] > best:
                best, word = dp[root]
        assert word is not None
        return best, word

    def counts(self, word):
        assert all(not (self.R[i] & self.L[j]) for i,j in zip(word,word[1:]+word[:1]))
        return tuple(int(t) for t in self.B[list(word)].sum(axis=0))

def integral(xs):
    fs = [F(float(max(0,x))).limit_denominator(10**7) for x in xs]
    den = math.lcm(*(f.denominator for f in fs))
    ws = [int(f*den) for f in fs]
    g = math.gcd(*ws)
    assert g
    return tuple(x//g for x in ws)

def solve(T, k):
    n = T.n
    rows = {}
    def insert(word):
        counts = T.counts(word)
        new = counts not in rows
        rows[counts] = word
        return new
    for v in range(n):
        insert((T.index[1 << v],)*k)
    insert(T.oracle((1,)*n,k)[1])
    # Cheap warm start with valid constant words, never a restriction on the oracle.
    for i in np.flatnonzero((T.R & T.L)==0):
        s = T.masks[i]
        if all((s | (1<<v)) not in T.index or
               (T.R[T.index[s | (1<<v)]] & T.L[T.index[s | (1<<v)]])
               for v in range(n) if not ((s>>v)&1)):
            insert((int(i),)*k)
    for _ in range(200):
        C = np.array(list(rows), dtype=float)
        lp = linprog([0]*n+[1], A_ub=np.column_stack((C,-np.ones(len(C)))),
                     b_ub=np.zeros(len(C)), A_eq=[[1]*n+[0]], b_eq=[1],
                     bounds=(0,None), method="highs-ds")
        assert lp.success, lp.message
        w = integral(lp.x[:-1])
        A, word = T.oracle(w,k)
        W = k*sum(w)
        if 8*A < 3*W:
            return ("strict", w, A, W, word)
        if insert(word):
            continue
        # The restricted LP dual is a law on legal words. Uniform rotation
        # converts its occurrence counts to marginals on individual copies.
        masses = integral(-lp.ineqlin.marginals)
        counts = list(rows)
        totals = [sum(m*c[v] for m,c in zip(masses,counts) if m) for v in range(n)]
        lo = F(min(totals), k*sum(masses))
        hi = F(A,W)
        assert lo <= hi
        law = [(m, tuple(T.masks[i] for i in rows[c])) for m,c in zip(masses,counts) if m]
        return ("bounds", lo, hi, w, law)
    raise RuntimeError("cutting-plane iteration limit")

def ring(T,k):
    G = nx.Graph()
    n = T.n
    G.add_nodes_from(range(k*n))
    for j in range(k):
        G.add_edges_from((j*n+u,j*n+v) for u,v in T.edges)
        G.add_edges_from((j*n+r,((j+1)%k)*n+l) for l,r in zip(T.ports[:2],T.ports[2:]))
    assert G.number_of_edges() == k*(len(T.edges)+2)
    assert not nx.number_of_selfloops(G) and nx.is_connected(G)
    assert max(dict(G.degree()).values())<=3 and not any(nx.triangles(G).values())
    assert nx.check_planarity(G)[0]
    return tuple(sorted(tuple(sorted(e)) for e in G.edges))

for items in bank.values():
    items.sort()
print("available presentations:", {tag:len(items) for tag,items in bank.items()}, flush=True)
exact = {k:Counter() for k in periods}
inexact = []
complete = Counter()
worst = (F(0),None)
jump = (F(-1),None)
tested = set()
stop = False
for rank in range(max(map(len,bank.values()))):
    for tag,items in bank.items():
        if rank >= len(items):
            continue
        ratio,_,_,n,edges,p = items[rank]
        if (edges,p) in tested:
            continue
        tested.add((edges,p))
        T = Transfer(n,edges,p)
        values = {}
        for k in periods:
            if time.monotonic()-start > 235:
                stop = True
                break
            ans = solve(T,k)
            if ans[0] == "strict":
                _,w,A,W,word = ans
                E = ring(T,k)
                print("STRICT", dict(tag=tag,k=k,n=n,patch=edges,ports=p,edges=E,
                      weights=w*k,W=W,A=A,max_word=tuple(T.masks[i] for i in word)), flush=True)
                stop = True
                break
            _,lo,hi,w,law = ans
            if lo != hi:
                inexact.append((tag,n,p,k,str(lo),str(hi)))
                continue
            chi = 1/lo
            exact[k][chi] += 1
            values[k] = chi
            if k!=2 and (chi>worst[0] or
                        (chi==worst[0] and len(law)<len(worst[1]["law"]))):
                ring(T,k)
                worst = (chi, dict(tag=tag,n=n,edges=edges,ports=p,k=k,
                         patch_alpha_ratio=str(ratio),weights=w,law=law))
            if k!=2 and 2 in values and chi-values[2]>jump[0]:
                ring(T,k)
                jump = (chi-values[2], dict(tag=tag,n=n,edges=edges,ports=p,k=k,
                        even=str(values[2]),odd=str(chi),weights=w,law=law))
        if len(values)==len(periods):
            complete[tag] += 1
        if stop:
            break
    if stop:
        break
print("complete presentations:", dict(complete))
for k,h in exact.items():
    print("k", k, "exact chi histogram", {str(x):h[x] for x in sorted(h)})
print("noncoincident rational bounds:", len(inexact), inexact[:5])
print("largest odd chi:", str(worst[0]), worst[1])
print("largest exact odd-minus-two gap:", str(jump[0]), jump[1])
```
