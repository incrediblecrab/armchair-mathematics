```python
from pathlib import Path
import ctypes as ct
import itertools, time
from collections import Counter, defaultdict, deque
import networkx as nx

work, = Path(".").glob("split14-*/lib.so")
work = work.parent.resolve()
common = r'''
from pathlib import Path
import ctypes as ct
import itertools, time
from collections import Counter, defaultdict, deque
import networkx as nx
work, = Path(".").glob("split14-*/lib.so")
work=work.parent.resolve()
lib=ct.CDLL(str(work/"lib.so"))
U=ct.c_uint32
def arr(A): return (U*len(A))(*A)
def adj(G): return [sum(1<<j for j in G[i]) for i in range(len(G))]
def g6(G): return nx.to_graph6_bytes(G,header=False).strip().decode()
def load(p): return [nx.from_graph6_bytes(s) for s in p.read_bytes().splitlines() if s]
def save(p,gs): p.write_text("".join(g6(G)+"\n" for G in gs))
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
def foldfree(G):
    A=adj(G)
    return not any(i!=j and not(a&~(b|1<<j))
                   for i,a in enumerate(A) for j,b in enumerate(A))
def inv(G):
    A=adj(G)
    return tuple(sorted((a.bit_count(),sum((a&A[j]).bit_count() for j in G[i]),
                         tuple(sorted(A[j].bit_count() for j in G[i])))
                        for i,a in enumerate(A)))
class Iso:
    def __init__(self):
        self.b=defaultdict(list)
        self.items=[]
    def add(self,G):
        bucket=self.b[inv(G)]
        if any(nx.is_isomorphic(G,F) for F in bucket): return False
        bucket.append(G)
        self.items.append(G)
        return True
def extensions(G):
    n=len(G)
    out=(U*(1<<n))()
    count=lib.grow(n,arr(adj(G)),out)
    for m in out[:count]:
        F=G.copy()
        F.add_node(n)
        F.add_edges_from((n,i) for i in bits(m))
        yield F
'''
(work/"common.py").write_text(common)
exec(common)
# All resistant cores have internal maximum degree <= 9: at an
# internal degree >=10 there are at most three vertices outside N[u].
# Guard u and use one mobile cop on the robber's component (cop-win).
# Thus raising the external degree cap does not add any internal
# degree-ten cores. Recover the representatives rather than assuming
# one-vertex extension through resistant parents exhausts them.
prev=load(work/"chain11.g6")
for n in (12,13,14):
    start=time.monotonic()
    family,parents=Iso(),Iso()
    for G in load(work/f"chain{n}.g6"): family.add(G)
    todo=deque()
    for G in prev:
        if parents.add(G): todo.append(G)
    cursor=0
    while cursor<len(family.items) or todo:
        if not todo:
            G=family.items[cursor]
            cursor+=1
            for v in range(n):
                F=G.copy()
                F.remove_node(v)
                F=nx.convert_node_labels_to_integers(F,ordering="sorted")
                if nx.is_connected(F) and parents.add(F): todo.append(F)
            continue
        F=todo.popleft()
        for G in extensions(F): family.add(G)
        if time.monotonic()-start>175:
            print("Time checkpoint at order",n,flush=True)
            break
    prev=family.items
    save(work/f"siblings{n}.g6",prev)
    ff=[G for G in prev if foldfree(G)]
    print("order",n,"resistant",len(prev),"fold-free",len(ff),
          "fold-free internal maximum degrees",dict(Counter(max(dict(G.degree()).values()) for G in ff)),
          "examined for deletions",cursor,"distinct parents found",len(parents.items),
          "queue",len(todo),"seconds",round(time.monotonic()-start,1),flush=True)
    if n==14:
        save(work/"ff14.g6",ff)
        print("Recovered representatives:",[g6(G) for G in ff],flush=True)
```

