```python
import itertools as it
import time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

# Close the two K8 fractional failures from turn 5 on every PLANAR restriction.
# Both have only labels 2 and 3. Replace each of four ordinary vertex colors
# by a triple, with Johnson distance exactly 2 between distinct triples.
four = [0b0000111, 0b0011001, 0b1100001, 0b0101010]
assert all(a.bit_count() == 3 for a in four)
assert all((a ^ b).bit_count() == 4 for a,b in it.combinations(four,2))
print("K8 residuals: both covered on every planar restriction by triples",four,flush=True)

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
idx = {e:i for i,e in enumerate(E)}
L0 = (2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1)
inc = {2,5,6,12,14,15,17,24,29}
L = tuple(l+2*(i in inc) for i,l in enumerate(L0))
unit = tuple(i for i,l in enumerate(L) if l==1)
print("icosahedral reference unit skeleton",unit,flush=True)

def lab(e,p):
    return 4*e+p

def simple_cycles():
    for s in G:
        def dfs(v,path):
            for w in G[v]:
                if w==s and len(path)>=3 and path[1]<v:
                    yield tuple(idx[tuple(sorted((a,b)))]
                                for a,b in zip(path,path[1:]+(s,)))
                elif w>s and w not in path and len(path)<7:
                    yield from dfs(w,path+(w,))
        yield from dfs(s,(s,))

def short_patterns(n):
    # A bad simple core cycle costs at most 7 and has odd total length.
    # Costs 1..7 determine parity and label uniquely at g=9.
    result=set()
    def gen(t,left,cs):
        if not t:
            if sum(cs)%2:
                result.add(tuple((9-c)//2 if c%2 else c//2 for c in cs))
            return
        for c in range(1,left-t+2):
            gen(t-1,left-c,cs+(c,))
    gen(n,7,())
    return sorted(result)

patterns={j:short_patterns(j) for j in range(3,8)}
base = []
for e in range(30):
    ls=[lab(e,p) for p in range(1,5)]
    base.append(ls)
    base.extend([-a,-b] for a,b in it.combinations(ls,2))
cycles=Counter()
for cyc in simple_cycles():
    cycles[len(cyc)]+=1
    base.extend([-lab(e,p) for e,p in zip(cyc,pat)] for pat in patterns[len(cyc)])
print("short core cycles",sorted(cycles.items()),"eligibility clauses",len(base),flush=True)

masks=[z for z in range(128) if z.bit_count()==3]
D=[[(a^b).bit_count()//2 for b in masks] for a in masks]
def var(v,a):
    return 121+35*v+a

terminal=[]
for v in G:
    vs=[var(v,a) for a in range(35)]
    terminal.append(vs)
    terminal.extend([-a,-b] for a,b in it.combinations(vs,2))
terminal.append([var(0,0)])
for e,(u,v) in enumerate(E):
    for p in range(1,5):
        for a in range(35):
            terminal.append([-lab(e,p),-var(u,a)]+
                            [var(v,b) for b in range(35) if p-1<=D[a][b]<=p])

def cover(fixed,secs):
    start=time.monotonic()
    with Solver(name="g4",bootstrap_with=base) as ps, Solver(name="g4",bootstrap_with=terminal) as ts:
        for i in fixed:
            ps.add_clause([lab(i,4)])
        if not ps.solve():
            print("ineligible skeleton",fixed,flush=True)
            return True
        dom=[tuple(p for p in range(1,5) if ps.solve(assumptions=[lab(e,p)]))
             for e in range(30)]
        print("unit subset",fixed,"feasible label domain sizes",
              sorted(Counter(map(len,dom)).items()),flush=True)
        boxes=0
        while time.monotonic()-start<secs:
            if not ps.solve():
                print("EXHAUSTED; exact (7:3) boxes",boxes,
                      "seconds",round(time.monotonic()-start,2),flush=True)
                return True
            assignment=set(ps.get_model())
            p=tuple(next(q for q in dom[e] if lab(e,q) in assignment) for e in range(30))
            ass=[lab(e,q) for e,q in enumerate(p)]
            if not ts.solve(assumptions=ass):
                print("INTEGRAL FAILURE lex p",p,"fixed",fixed,"after boxes",boxes,flush=True)
                return False
            def witness():
                mod=set(ts.get_model())
                a=[next(j for j in range(35) if var(v,j) in mod) for v in range(12)]
                ds=[D[a[u]][a[v]] for u,v in E]
                assert all(q-1<=d<=q for q,d in zip(p,ds))
                return ds
            ds=witness()
            # Preserve free adjacent labels already co-covered, then enlarge
            # this box wherever the palette CSP allows another adjacent label.
            order=sorted(range(30),key=lambda e:(len(dom[e]),e))
            todo=[]
            for e in order:
                extra=[q for q in dom[e] if q!=p[e] and abs(q-p[e])==1]
                old=[q for q in extra if q-1<=ds[e]<=q]
                if old:
                    ass.append(lab(e,old[0]))
                elif extra:
                    todo.append((e,extra))
            for e,extra in todo:
                for q in extra:
                    if ts.solve(assumptions=ass+[lab(e,q)]):
                        ass.append(lab(e,q))
                        ds=witness()
                        break
            block=[lab(e,q) for e in range(30) for q in dom[e] if not q-1<=ds[e]<=q]
            assert not any(v in assignment for v in block)
            ps.add_clause(block)
            boxes+=1
            if boxes in (1000,10000,50000):
                print("boxes",boxes,"seconds",round(time.monotonic()-start,2),flush=True)
        print("PARTIAL boxes",boxes,"seconds",round(time.monotonic()-start,2),flush=True)
        return None

until=time.monotonic()+240
result=cover(unit,100)
if result is True:
    for q in unit:
        if time.monotonic()>until-2:
            break
        if cover(tuple(i for i in unit if i!=q),min(35,until-time.monotonic())) is False:
            break
```
