```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="heavy311-", dir=".")).resolve()
src = r'''
from collections import Counter
from itertools import product
from math import comb, factorial
from pathlib import Path
import json
import networkx as nx

W = Path(__file__).resolve().parent
profiles = [(0,4,7,3,10),(0,5,6,3,9),(0,5,6,3,10),
            (0,5,6,4,10),(1,5,5,2,11)]

def rooted(G, color, v, parent):
    children = [rooted(G,color,w,v) for w in G[v] if w != parent]
    keys = sorted(k for k,a in children)
    aut = 1
    for k,a in children:
        aut *= a
    for m in Counter(keys).values():
        aut *= factorial(m)
    return (color[v],tuple(keys)),aut

def component(G,color):
    # A canonically selected rooted type; orbit-stabilizer restores unrooted aut.
    roots = [rooted(G,color,v,None) for v in G]
    k,a = min(roots)
    return k,a*sum(t == k for t,b in roots)

def stock(n):
    out = {}
    trees = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    for G in trees:
        b = nx.bipartite.color(G)
        for flip in (0,1):
            c = {v:b[v]^flip for v in G}
            k,a = component(G,c)
            out.setdefault(k,(G,c,a))
    return out

def treecount(t,b):
    if t*b == 0:
        return int(t+b == 1)
    return t**(b-1)*b**(t-1)

def expected(r,p,q,h):
    t,b = q+r,p+r
    if h == t+b-1:
        alltrees = treecount(t,b)
        return alltrees if not r else alltrees*(t*b-h)//(t*b)
    assert h == t+b-2 and not r
    return sum(comb(t,i)*comb(b,j)*treecount(i,j)*treecount(t-i,b-j)
               for i in range(t+1) for j in range(b+1))//2

def make():
    lib = {n:stock(n) for n in range(1,13)}
    cache = {}
    for idx,(r,p,q,l,h) in enumerate(profiles):
        n = 11+r
        if (r,p,q,h) not in cache:
            classes = {}
            def put(parts):
                G = nx.Graph()
                colors = {}
                baseaut = 1
                offset = 0
                component_keys = []
                for key in parts:
                    T,c,a = lib[len_of[key]][key]
                    ren = {v:offset+i for i,v in enumerate(sorted(T))}
                    G.add_nodes_from(ren.values())
                    G.add_edges_from((ren[v],ren[w]) for v,w in T.edges())
                    colors.update({ren[v]:x for v,x in c.items()})
                    offset += len(T)
                    baseaut *= a
                    component_keys.append(key)
                for m in Counter(component_keys).values():
                    baseaut *= factorial(m)
                A = [v for v in G if not colors[v]]
                B = [v for v in G if colors[v]]
                if (len(A),len(B)) != (q+r,p+r):
                    return
                marks = [(None,None)] if not r else [(u,v) for u,v in product(A,B) if not G.has_edge(u,v)]
                for u,v in marks:
                    if r:
                        c = dict(colors)
                        c[u],c[v] = 2,3
                        k,a = component(G,c)
                    else:
                        k,a = tuple(sorted(parts)),baseaut
                    if k in classes:
                        continue
                    physical = {}
                    physical.update(zip([x for x in A if x!=u],range(p,p+q)))
                    physical.update(zip([x for x in B if x!=v],range(p)))
                    if r:
                        physical[u]=physical[v]=10
                    E = sorted((physical[x],physical[y]) for x in A for y in G[x])
                    assert len(E)==h and all(x!=y for x,y in E)
                    group = factorial(p)*factorial(q)
                    assert group%a==0
                    classes[k] = (E,group//a)
            len_of = {key:i for i,things in lib.items() for key in things}
            if h == n-1:
                for key in lib[n]:
                    put((key,))
            else:
                assert h==n-2
                for i in range(1,n//2+1):
                    for k1,k2 in product(lib[i],lib[n-i]):
                        if i!=n-i or k1<=k2:
                            put((k1,k2))
            cache[r,p,q,h] = sorted(classes.values())
        rows = cache[r,p,q,h]
        total = sum(mult for _,mult in rows)
        assert total == expected(r,p,q,h), (idx,total,expected(r,p,q,h))
        (W/f"forests{idx}.json").write_text(json.dumps(rows,separators=(",",":")))
        print(idx,profiles[idx],"classes",len(rows),"labeled",total,flush=True)

if __name__=="__main__":
    make()
'''
(work / "forests.py").write_text(src)
import runpy, shutil
print("WORK", work, flush=True)
runpy.run_path(str(work / "forests.py"), run_name="__main__")
from pysat.solvers import Solver
for name in ("g3","g4","cadical195","lingeling"):
    try:
        with Solver(name=name, bootstrap_with=[[1],[-1]], with_proof=True) as s:
            print(name, s.solve(), s.get_proof())
    except Exception as e:
        print(name, type(e).__name__, str(e))
print("proof checkers:", {x: shutil.which(x) for x in ("drat-trim","gratgen","gcc","g++")})
```
