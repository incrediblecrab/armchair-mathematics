```python
from pathlib import Path
from itertools import combinations
from collections import Counter
import random
import networkx as nx

# Look only for relevant inputs inside the task directory.
files = [str(p) for p in Path(".").rglob("*")
         if p.is_file() and (p.suffix.lower() in {".g6", ".s6", ".g6z", ".cc", ".mc"}
                             or any(s in p.name.lower() for s in ("snark", "oddness", "catalogue")))]
print("local catalogue candidates:", sorted(files)[:80], flush=True)

# Independently reconstruct possible catalogue members. Keep a graph only
# after proving cyclic 4-edge-connectivity and computing its exact oddness.
P = nx.petersen_graph()
ports = tuple(sorted(set(P[0]) - {1}) + sorted(set(P[1]) - {0}))
pv = sorted(set(P) - {0, 1})
pe = [(pv.index(u), pv.index(v)) for u, v in P.edges if u in pv and v in pv]
pt = [pv.index(v) for v in ports]

def build(core, words):
    # Token t is one two-terminal side of Petersen 4-pole number t//2.
    G = nx.Graph()
    G.add_nodes_from(range(44))
    for j in range(5):
        G.add_edges_from((4+8*j+u, 4+8*j+v) for u, v in pe)
    for (u,v), word in zip(core, words):
        for t in word:
            a = 4+8*(t//2)
            i = 2*(t%2)
            G.add_edge(u, a+pt[i])
            u = a+pt[i+1]
        G.add_edge(u,v)
    return G

def cyclic4(G):
    if (len(G) != 44 or any(d != 3 for _,d in G.degree()) or
        nx.number_of_selfloops(G) or not nx.is_connected(G)):
        return False
    edges = list(G.edges)
    ix = {tuple(sorted(e)):i for i,e in enumerate(edges)}
    sig = [0]*len(edges)
    for j,cycle in enumerate(nx.cycle_basis(G)):
        for u,v in zip(cycle,cycle[1:]+cycle[:1]):
            sig[ix[tuple(sorted((u,v)))]] |= 1<<j
    # A cut is exactly a set orthogonal to the cycle space.
    if 0 in sig or len(set(sig)) != len(sig):
        return False
    rev = {s:i for i,s in enumerate(sig)}
    for i,j in combinations(range(len(edges)),2):
        k = rev.get(sig[i]^sig[j],-1)
        if k>j and not (set(edges[i]) & set(edges[j]) & set(edges[k])):
            return False
    return True

def oddness(G):
    n = len(G)
    nb = [sum(1<<w for w in G[v]) for v in range(n)]
    partner = [-1]*n
    best = n+1
    def visit(mask):
        nonlocal best
        if not mask:
            unused=(1<<n)-1
            odd=0
            while unused:
                v=(unused & -unused).bit_length()-1
                prev=-1
                length=0
                while unused>>v & 1:
                    unused ^= 1<<v
                    length+=1
                    options=nb[v] & ~(1<<partner[v])
                    if prev>=0:
                        options &= ~(1<<prev)
                    prev,v=v,(options & -options).bit_length()-1
                odd+=length%2
            best=min(best,odd)
            return
        scan=mask
        mind=4
        while scan:
            b=scan & -scan
            scan-=b
            w=b.bit_length()-1
            choices=nb[w]&mask
            d=choices.bit_count()
            if d<mind:
                mind,v,opts=d,w,choices
                if d<=1:
                    break
        while opts:
            b=opts & -opts
            opts-=b
            w=b.bit_length()-1
            partner[v],partner[w]=w,v
            visit(mask ^ (1<<v) ^ b)
            if best<4:
                return
    visit((1<<n)-1)
    return best  # exact if >=4; otherwise a sufficient witness to reject

cores = [
    [(0,0),(1,1),(2,2),(0,3),(1,3),(2,3)],
    [(0,0),(1,1),(2,2),(3,3),(0,1),(2,3)]
]
rng=random.Random(440031)
counts=Counter()
hits=[]
for trial in range(1200):
    typ=trial%2
    core=cores[typ]
    lens=[2 if u==v else 0 for u,v in core]
    for _ in range(10-sum(lens)):
        lens[rng.randrange(6)]+=1
    tokens=list(range(10))
    rng.shuffle(tokens)
    words=[]
    for d in lens:
        words.append(tokens[:d])
        del tokens[:d]
    G=build(core,words)
    counts[typ,"built"]+=1
    if not cyclic4(G):
        continue
    counts[typ,"cyclic4"]+=1
    o=oddness(G)
    counts[typ,"oddness>=4" if o>=4 else "oddness<4"]+=1
    if o==4 and not any(nx.is_isomorphic(G,H) for H in hits):
        hits.append(G)
        print("MEMBER",typ,words,nx.to_graph6_bytes(G,header=False).strip().decode(),flush=True)
print("filter counts:",sorted(counts.items()))
print("distinct verified members reconstructed:",len(hits))
```
