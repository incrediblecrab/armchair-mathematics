```python
from pathlib import Path
from tempfile import mkdtemp
import shutil, importlib.util, sys

work = Path(mkdtemp(prefix="sivaraman14-", dir=".")).resolve()
print("Work directory:", work, flush=True)
print("Local census files:", [str(p) for p in Path(".").glob("**/*")
      if p.is_file() and (p.suffix in (".g6", ".graph6") or "core" in p.name.lower())][:100])
print("Enumeration tools:", {s: shutil.which(s) for s in ("geng", "nauty-geng", "g++")},
      {s: bool(importlib.util.find_spec(s)) for s in ("igraph", "pynauty")}, flush=True)

source = r'''
import itertools
from collections import defaultdict, Counter
import networkx as nx
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def rows(g6):
    g = nx.from_graph6_bytes(g6.encode())
    return tuple(sum(1 << j for j in g[i]) for i in range(len(g)))

def comps(A, m):
    while m:
        u = m & -m
        c = 0
        while u:
            c |= u
            m &= ~u
            z = 0
            for i in bits(u):
                z |= A[i]
            u = z & m
        yield c

def copwin(A, c):
    while c & (c-1):
        for i in bits(c):
            n = (A[i] | 1 << i) & c
            if any(not (n & ~(A[j] | 1 << j)) for j in bits(A[i] & c)):
                c ^= 1 << i
                break
        else:
            return False
    return True

def p6(A):
    def extend(i, avail, k):
        a = A[i] & avail
        if k == 1:
            return bool(a)
        left = avail & ~A[i]
        return any(extend(j, left, k-1) for j in bits(a))
    allv = (1 << len(A))-1
    return any(extend(i, allv ^ (1 << i), 5) for i in range(len(A)))

def augment(H, masks, edges=()):
    n = len(H)
    A = list(H) + [0]*(1+len(masks))
    def edge(i,j):
        A[i] |= 1 << j
        A[j] |= 1 << i
    for a,m in enumerate(masks, n+1):
        edge(n,a)
        for i in bits(m):
            edge(i,a)
    for i,j in edges:
        edge(n+1+i,n+1+j)
    return A

def expand_table(H):
    n = len(H)
    E = np.zeros(1 << n, dtype=np.uint16)
    for i in range(n):
        b = 1 << i
        E[b:2*b] = E[:b] | (b | H[i])
    return E

def game(A, n, E):
    # One stationary guard on v=n; both other cops use all displayed vertices.
    # S[a,b] is a set of cop-turn robber positions in H, not a yes/no flag.
    full = (1 << n)-1
    cl = [m | 1 << i for i,m in enumerate(A)]
    nh = np.array([m & full for m in cl], dtype=np.uint16)
    dest = [list(bits(m)) for m in cl]
    S = full ^ (nh[:,None] | nh[None,:])
    while S.any():
        reply = E[S]
        one = np.array([np.bitwise_and.reduce(reply[d], axis=0) for d in dest])
        two = np.array([np.bitwise_and.reduce(one[:,d], axis=1) for d in dest]).T
        T = S & two
        if np.array_equal(T,S):
            break
        S = T
    return S

def analyze(g6):
    H = rows(g6)
    n = len(H)
    v,x = n,n+1
    full = (1 << n)-1
    E = expand_table(H)
    assert n == 14 and not p6(H)
    M = np.arange(1 << n, dtype=np.uint16)
    ok = np.array([0 < m.bit_count() <= 10 for m in range(1 << n)])
    # v,x prepended to an induced four-vertex path in H.
    for i in range(n):
        for j in bits(H[i]):
            for k in bits(H[j] & ~(H[i] | 1 << i)):
                for l in bits(H[k] & ~(H[i] | H[j] | 1 << i | 1 << j)):
                    path = (1 << i) | (1 << j) | (1 << k) | (1 << l)
                    ok &= (M & path) != (1 << i)
    single = {}
    counts = Counter()
    for m in map(int, np.flatnonzero(ok)):
        cs = [c for c in comps(H,full ^ m) if not copwin(H,c)]
        if not cs:
            continue
        if m.bit_count() == 10:
            assert len(cs) == 1 and cs[0].bit_count() == 4
            assert all((H[j] & cs[0]).bit_count()==2 for j in bits(cs[0]))
        A = augment(H,[m])
        if p6(A):
            continue
        counts["structural singles"] += 1
        S = game(A,n,E)
        start = int(S[v,v]) & int(E[S[x,x]])
        if start:
            single[m] = start, int(S[x,x]), cs
    print("CORE", g6, "structural singles", counts["structural singles"],
          "game singles by size", dict(sorted(Counter(m.bit_count() for m in single).items())),
          "mask/start incidences", sum(q[0].bit_count() for q in single.values()), flush=True)
    pair = {}
    for a,b in itertools.combinations_with_replacement(single,2):
        common = single[a][0] & single[b][0]
        if not common:
            continue
        for adj in (0,1):
            A = augment(H,[a,b],[(0,1)] if adj else [])
            if p6(A):
                continue
            S = game(A,n,E)
            starts = common & int(S[v,v]) & int(E[S[x,x+1]])
            if starts:
                pair[a,b,adj] = starts
    def starts2(a,b):
        return pair.get((min(a,b),max(a,b),0),0)
    # For each distinguished attachment and entry, record which starts
    # each nonadjacent pair of exits can witness on the SAME displayed graph.
    witnesses = defaultdict(list)
    triples = 0
    for masks in itertools.combinations_with_replacement(single,3):
        a,b,d = masks
        common = starts2(a,b) & starts2(b,d) & starts2(a,d)
        if not common:
            continue
        queries = []
        for j,m in enumerate(masks):
            y,z = masks[:j]+masks[j+1:]
            if y == m or z == m:
                continue
            for c in single[m][2]:
                for i in bits(m & ~y & ~z):
                    if H[i] & c:
                        for q in comps(H,c & ~H[i]):
                            if y & q and z & q:
                                queries.append((j,m,y,z,c,i,q))
        if not queries:
            continue
        A = augment(H,masks)
        if p6(A):
            continue
        triples += 1
        S = game(A,n,E)
        common &= int(S[v,v])
        for j,m,y,z,c,i,q in queries:
            xx = x+j
            t = q & int(S[xx,i])
            s = c & int(S[xx,xx]) & int(E[t])
            starts = common & int(E[s])
            if starts:
                witnesses[m,c,i].append((y,z,starts))
    active = {m: data[0] for m,data in single.items()}
    history = []
    while True:
        history.append((len(active),sum(a.bit_count() for a in active.values())))
        new = {}
        for m,rs in active.items():
            valid = 0
            for c in single[m][2]:
                cr = rs & int(E[c & single[m][1]])
                for i in bits(m):
                    if H[i] & c:
                        ir = 0
                        for y,z,st in witnesses[m,c,i]:
                            ir |= st & active.get(y,0) & active.get(z,0)
                        cr &= ir
                        if not cr:
                            break
                valid |= cr
            if valid:
                new[m] = valid
        if new == active:
            break
        active = new
    print("pair types (adjacency, identical masks):",
          dict(Counter((e,a==b) for a,b,e in pair)), "structural exit triples tested", triples,
          "pruning (masks,mask/start incidences)", history, "survivors", active, flush=True)
    return active
'''
(work / "coretest.py").write_text(source)
sys.path.insert(0,str(work))
from coretest import analyze
analyze("MHCIIiRhTkXHuczG?")
```
