```python
from pathlib import Path
import tempfile
work = Path(tempfile.mkdtemp(prefix="pentaseam-"))
src = r'''
from itertools import combinations, product
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
import networkx as nx

def edge(u,v):
    return tuple(sorted((u,v)))
# S_i=i, T_i=5+i, retained pole=10, deleted pole=11.
E = [edge(i,(i+1)%5) for i in range(5)]
E += [edge(5+i,5+(i+1)%5) for i in range(5)]
E += [edge(i,5+i) for i in range(5)]
E += [edge((i+1)%5,5+i) for i in range(5)]
E += [edge(5+i,10) for i in range(5)]
ix = {e:i for i,e in enumerate(E)}
disk = nx.Graph(E)
ico = disk.copy()
ico.add_edges_from((11,i) for i in range(5))
glue = lambda v: v if v<5 else v+6
whole = nx.Graph(E + [edge(glue(u),glue(v)) for u,v in E])
assert (len(E), len(whole), whole.number_of_edges()) == (25,17,45)
assert nx.check_planarity(whole)[0]
def shortcycles(G):
    out=[]
    for s in G:
        def dfs(p):
            for v in G[p[-1]]:
                if v==s and len(p)>=3 and p[1]<p[-1]:
                    out.append(tuple(edge(a,b) for a,b in zip(p,p[1:]+[s])))
                elif len(p)<5 and v>s and v not in p:
                    dfs(p+[v])
        dfs([s])
    return out
DC = [tuple(ix[e] for e in c) for c in shortcycles(disk)]
WC = shortcycles(whole)
# Code 0,1,2 denotes even length 2,4,6, respectively.
bad={}
for n in (3,4,5):
    rows=np.asarray(list(product(range(3),repeat=n)),dtype=np.int16)
    shortest=np.array([2,3,1])[rows]
    sums=shortest.sum(axis=1)
    odd=sums + (1-sums%2)*np.array([3,1,5])[rows].min(axis=1)
    bad[n]=odd<7
def locally_good(A):
    ok=np.ones(len(A),dtype=bool)
    for c in DC:
        key=A[:,c[0]].astype(np.int16)
        for j in c[1:]: key=3*key+A[:,j]
        ok &= ~bad[len(c)][key]
    return ok

centers=[]
for p in range(12):
    q=max(nx.single_source_shortest_path_length(ico,p),key=nx.single_source_shortest_path_length(ico,p).get)
    if p>q: continue
    rings=[set(ico[p]),set(ico[q])]
    centers.append(bytes(0 if any(u in ring and v in ring for ring in rings) else 2 for u,v in E))
assert len(set(centers))==6
perms=[]
for sign,r in product((1,-1),range(5)):
    def f(v):
        if v<5: return (r+sign*v)%5
        if v<10: return 5+(r+sign*(v-5)-(sign==-1))%5
        return 10
    perms.append(tuple(ix[edge(f(u),f(v))] for u,v in E))
def orbit(t):
    return {bytes(t[j] for j in p) for p in perms}
def sigcanon(s):
    return min(bytes(s[j] for j in p[:5]) for p in perms)

def generate():
    out=set()
    for b in centers:
        a=np.frombuffer(b,dtype=np.uint8)
        parts=[a.reshape(1,-1)]
        for d in (1,2,3):
            idx=np.array(list(combinations(range(25),d)))
            for delta in product((1,2),repeat=d):
                s=np.tile(a,(len(idx),1))
                s[np.arange(len(idx))[:,None],idx]=(a[idx]+delta)%3
                parts.append(s)
        a=np.vstack(parts)
        out.update(map(bytes,a[locally_good(a)]))
    return sorted(out)

if __name__=="__main__":
    from pathlib import Path
    A=generate()
    Path(__file__).with_name("disks.bin").write_bytes(b"".join(A))
    sig=Counter(a[:5] for a in A)
    groups=defaultdict(list)
    for s,n in sig.items(): groups[sigcanon(s)].append(n)
    assert all(len(set(ns))==1 for ns in groups.values())
    print("core cycles by length (disk,whole):",Counter(map(len,DC)),Counter(map(len,WC)))
    print("distinct eligible labeled disks:",len(A),"distinct signatures:",len(sig))
    print("ordered seam-matching pairs before global odd-girth check:",sum(n*n for n in sig.values()))
    print("signature orbit representative : orientations, disks per orientation")
    for s,ns in sorted(groups.items(),key=lambda z:-max(z[1])):
        print("".join(str(2*x+2) for x in s),len(ns),ns[0])
'''
(work/"core.py").write_text(src)
print("work directory:",work,flush=True)
import runpy
runpy.run_path(str(work/"core.py"),run_name="__main__")
```
