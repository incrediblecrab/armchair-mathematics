```python
from pathlib import Path
import tempfile, shutil
print("cwd entries:", sorted(p.name for p in Path.cwd().iterdir())[:100])
print("tools:", {x: shutil.which(x) for x in ("geng","nauty-geng","genreg","shortg","nauty-shortg","g++","clang++")})
work = Path(tempfile.mkdtemp(prefix="shore_ring_", dir="."))
print("work:", work)

src = r'''
import itertools as it
import numpy as np
import networkx as nx
from collections import Counter

def canon(w):
    d = {}
    return tuple(d.setdefault(x,len(d)) for x in w)

pairs = [p for p in it.product(range(4),repeat=2) if p[0]!=p[1]]
states = [a+b for a in pairs for b in pairs]
sid = {s:i for i,s in enumerate(states)}
oi = {}
O = np.empty((144,144), dtype=np.int16)
for i,s in enumerate(states):
    for j,t in enumerate(states):
        w = canon(s+t)
        O[i,j] = oi.setdefault(w,len(oi))
words = list(oi)
K = len(words)
assert K == 868
reps = sorted({sid[canon(s)] for s in states})
repnum = {s:r for r,s in enumerate(reps)}
rr = np.array([repnum[sid[w[:4]]] for w in words])
cc = np.array([sid[w[4:]] for w in words])
def enc(b):
    return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")
def dec(x):
    return np.unpackbits(np.frombuffer(x.to_bytes((K+7)//8,"little"),dtype=np.uint8),bitorder="little")[:K]
D = enc(np.isin(np.arange(K),np.diag(O)))
trans = np.array([oi[canon(w[4:]+w[:4])] for w in words])
def transpose(x):
    return enc(dec(x)[trans])
def prod(a,b):
    v = dec(a)[O[reps]] @ dec(b)[O]
    return enc(v[rr,cc] != 0)

def ends(w):
    return (w[1],w[3],w[4],w[6]),(w[0],w[2],w[5],w[7])
def word(p,e):
    return (e[0],p[0],e[1],p[1],p[2],e[2],p[3],e[3])
perms = list(it.permutations(range(4)))
back = []
for pi in perms:
    dest = []
    for w in words:
        p,e = ends(w)
        dest.append(oi[canon(word([p[i] for i in pi],[e[i] for i in pi]))])
    back.append(np.argsort(dest))
back = np.array(back)
def oriented(x):
    return [enc(row) for row in dec(x)[back]]
bidx = {ends(s+t):int(O[i,j]) for i,s in enumerate(states) for j,t in enumerate(states)}

def shore(G):
    ports = sorted(v for v in G if G.degree(v)==2)
    assert len(ports)==4 and all(G.degree(v) in (2,3) for v in G)
    adj = {v:tuple(G[v]) for v in G}
    order = []
    while len(order)<len(G):
        order.append(max(set(G)-set(order), key=lambda v:(sum(u in order for u in adj[v]),G.degree(v),-v)))
    last = [[] for _ in order]
    for v in G:
        if len(adj[v])==3:
            last[max(order.index(u) for u in adj[v])].append(adj[v])
    color = {}
    bits = np.zeros(K,np.uint8)
    def dfs(k,used):
        if k == len(order):
            p = tuple(color[v] for v in ports)
            ext = []
            for v in ports:
                a,b = (color[u] for u in adj[v])
                ext.append((a,b) if a!=b else tuple(set(range(4))-{a,color[v]}))
            for e in it.product(*ext):
                bits[bidx[p,e]]=1
            return
        v = order[k]
        forbidden = {color[u] for u in adj[v] if u in color}
        for c in range(min(used+1,4)):
            if c in forbidden: continue
            color[v]=c
            if all(len({color[a],color[b],color[d]})==2 for a,b,d in last[k]):
                dfs(k+1,max(used,c+1))
            del color[v]
    dfs(0,0)
    return enc(bits)

def minima(xs):
    ans = []
    for x in sorted(set(xs),key=lambda x:(x.bit_count(),x)):
        if not any((y&x)==y for y in ans): ans.append(x)
    return ans
def first_test(rel):
    A = minima(x for x in rel if x)
    at = [transpose(x) for x in A]
    misses, bad, two, sizes = 0,0,0,Counter()
    for a in A:
        for b in A:
            ab = prod(a,b)
            two += not bool(ab&D)
            bad += sum(not bool(ab&ct) for ct in at)
            misses += not any((ab&c)==c for c in A)
            sizes[ab.bit_count()] += 1
    print("nonempty minimal:",len(A),"sizes:",dict(Counter(x.bit_count() for x in A)))
    print("two/triple zero diagonals:",two,bad,"of",len(A)**2,len(A)**3,
          "; products containing no minimal seed:",misses,"; product size range:",(min(sizes),max(sizes)))
'''
(work/"rings.py").write_text(src)
exec(src)
atlas = [g for g in nx.graph_atlas_g() if len(g)>=4 and nx.is_connected(g)
         and sorted(dict(g.degree()).values())==[2]*4+[3]*(len(g)-4)]
rel = {}
for g in atlas:
    for pi,x in zip(perms,oriented(shore(g))):
        rel.setdefault(x,(nx.to_graph6_bytes(g,header=False).strip(),pi))
print("atlas shores by order:",dict(Counter(map(len,atlas))),"distinct oriented relations:",len(rel))
first_test(rel)
```
