```python
from pathlib import Path
w = Path("/tmp/chow-cut-u4gfyb2m")
(w / "search.py").write_text(r'''
from experiment import *
import json, random, time, networkx as nx
from pathlib import Path
from collections import defaultdict, Counter
from itertools import product, combinations_with_replacement
from math import comb
from networkx.algorithms.isomorphism import categorical_node_match

W = Path(__file__).parent
def runpath(s, path):
    m = seed(s)
    for gen in path:
        ans = m.closecut(tuple(gen))
        assert ans is not None, gen
        m = m.extend(ans[1])
    return m

# In a product lattice every nonempty modular cut is rectangular:
# lift each coordinate to a flat with the other coordinates at top;
# the intersection across distinct coordinates is a modular meet.
# In U_(n-1,n), incomparable minimal members of a modular cut must
# have union E, hence pairwise disjoint complements of size >= 2.
# Conversely these complements define a cut: proper supersets of
# different minima still have union E and still form nonmodular pairs
# if incomparable. n<=5 allows at most two such complements.
def localtypes(n):
    E = (1<<n)-1
    out = [(f"P{k}",(1<<k)-1,(1<<k)-1) for k in range(n-1)]
    out.append((f"P{n-1}",E,E))
    for a in range(2,n):
        for b in range(a,n-a+1):
            out.append((f"N{a}{b}",E^((1<<a)-1),E^(((1<<b)-1)<<a)))
    return out

def firstcuts(s):
    A,B = localtypes(4),localtypes(s+1)
    if s==3:
        it = combinations_with_replacement(A,3)
    else:
        it = ((a,b,c) for (a,b),c in product(combinations_with_replacement(A,2),B))
    for ts in it:
        if all(a==b for name,a,b in ts):
            continue
        gen = tuple(sum(v[j]<<(4*i) for i,v in enumerate(ts)) for j in (1,2))
        yield tuple(v[0] for v in ts), gen, ts

# The ranked cyclic flats determine the full rank function. Compress
# indistinguishable points into classes, colored by their multiplicity.
def iso_data(m):
    cf = m.cyclic()
    pts = Counter(tuple(j for j,(f,k) in enumerate(cf) if f>>i&1)
                  for i in range(m.n))
    graph = nx.Graph()
    for j,(f,k) in enumerate(cf):
        graph.add_node(j,c=("f",k,f.bit_count()))
    for i,(js,z) in enumerate(sorted(pts.items())):
        p = -i-1
        graph.add_node(p,c=("p",z))
        graph.add_edges_from((p,j) for j in js)
    sig = (m.r,tuple(sorted((k,f.bit_count()) for f,k in cf)),
           tuple(sorted((len(js),z) for js,z in pts.items())))
    return sig,graph

class IsoTable:
    def __init__(self):
        self.by = defaultdict(list)
    def admit(self,m):
        sig,g = iso_data(m)
        for h in self.by[sig]:
            if nx.is_isomorphic(g,h,node_match=categorical_node_match("c",None)):
                return False
        self.by[sig].append(g)
        return True

def record(m,path,pattern):
    g = m.gamma()
    # Distinct cover labels in a chain give <= n!/(n-r)! chains;
    # over all last labels, prefixes ending at one flat satisfy the
    # same bound, so the int64 additions in gamma are exact here.
    import math
    assert math.perm(m.n,m.r) < 2**63 and all(v>0 for v in g)
    d,vs = sturm(g)
    rec = dict(r=m.r,n=m.n,path=path,pattern=pattern,flats=len(m.f),
               cyclic=len(m.cyclic()),g=g,gap=gaps(g),sturm=[int(d),list(map(int,vs))])
    if vs[0]-vs[1] != d:
        print("STURM FAILURE",json.dumps(rec),flush=True)
    return rec

def save(name,rows):
    (W/name).write_text(json.dumps(rows))
def load(name):
    return json.loads((W/name).read_text())
''')
import sys
sys.path.insert(0,str(w))
from search import *
for s in (3,4):
    start = time.monotonic()
    m = seed(s)
    table = IsoTable()
    recs, nt = [], 0
    for pattern,gen,ts in firstcuts(s):
        nt += 1
        key,c = m.closecut(gen)
        # Independently construct the entire cut as a rectangle.
        expected = np.ones(len(m.f),bool)
        for i,(_,a,b) in enumerate(ts):
            f = m.f >> (4*i)
            expected &= ((f&a)==a) | ((f&b)==b)
        assert np.array_equal(expected,c)
        q = m.extend(c)
        if table.admit(q):
            recs.append(record(q,[gen],pattern))
    save(f"depth1-{s}.json",recs)
    print("s",s,"cut orbits",nt,"unmarked iso types",len(recs),
          "distinct G",len({tuple(z['g']) for z in recs}),
          "Sturm profiles",Counter(str(z["sturm"]) for z in recs),
          "gap range",min(z['gap'] for z in recs),max(z['gap'] for z in recs),
          "elapsed",round(time.monotonic()-start,2),flush=True)
    for z in sorted(recs,key=lambda z:z["gap"])[:3]:
        print("small gap:",json.dumps(z),flush=True)
```
