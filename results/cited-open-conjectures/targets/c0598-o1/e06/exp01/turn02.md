```python
from pathlib import Path
import pickle, time, shutil

work = Path("/home/runner/work/_temp/w/kg93_cj6o4er5")
module = r'''
from itertools import combinations
from functools import lru_cache
from collections import Counter
import pickle
from pathlib import Path

work = Path(__file__).parent
with (work/"seeds.pkl").open("rb") as f:
    T,N,a,b,outer_reps,root_reps,classes,outside = pickle.load(f)
n = len(T)
B = [1 << i for i in range(n)]
U = (1 << n)-1
def mask(p):
    return sum(B[i] for i in p)
def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z
def domain(p):
    r = mask(p)
    d = r
    for v in bits(U ^ r):
        ns = [i for i,w in enumerate(p) if N[v] & B[w]]
        if len(ns) == 1 or (len(ns) == 2 and ns[1]-ns[0] in (1,5)):
            continue
        d |= B[v]
    return d

def blockers(clauses):
    tab = {}
    for h in clauses:
        for i in bits(h):
            key = h ^ B[i]
            tab[key] = tab.get(key,0) | B[i]
    return tab

def extensions_rule(tab):
    @lru_cache(32768)
    def ban(z):
        ans = 0
        sub = z
        while sub:
            ans |= tab.get(sub,0)
            sub = (sub-1) & z
        return ans
    return ban

def path_clauses(p):
    root = mask(p)
    d = domain(p)
    ext = d ^ root
    clauses = set()
    for t in range(2,7):
        ban = extensions_rule(blockers(clauses))
        found = set()
        def visit(s,v,free,z,depth,k):
            opts = free & N[v] & ~ban(z)
            if k == t:
                opts &= root
            if depth-k == 6-t:
                opts &= ext
            if depth == 5:
                opts &= ~((B[s]<<1)-1)
                if opts & root:
                    found.add(z)
                for w in bits(opts & ext):
                    found.add(z | B[w])
                return
            nxt = free & ~N[v]
            for w in bits(opts):
                e = B[w] & ext
                visit(s,w,nxt & ~B[w],z|e,depth+1,k+bool(e))
        for s in bits(ext if t == 6 else d):
            e = B[s] & ext
            visit(s,s,d ^ B[s],e,1,int(bool(e)))
        assert all(h.bit_count() == t for h in found)
        clauses.update(found)
        ban.cache_clear()
    return clauses

def cycles(h):
    def extend(s,v,free,path,k,first):
        opts = free & N[v]
        if k >= 3:
            for w in bits(opts & N[s] & ~((B[first]<<1)-1)):
                yield path | B[w]
        if k < 5+1-1:
            nxt = free & ~N[v]
            for w in bits(opts & ~N[s]):
                yield from extend(s,w,nxt & ~B[w],path|B[w],k+1,first)
    for s in bits(h):
        higher = h & ~((B[s]<<1)-1)
        for v in bits(higher & N[s]):
            yield from extend(s,v,higher ^ B[v],B[s]|B[v],2,v)

def has_clause(z,clauses):
    s = z
    while s:
        if s in clauses:
            return True
        s = (s-1) & z
    return False

reps = [cls[0][0] for _,cls in sorted(classes.items())]
'''
(work/"searchlib.py").write_text(module)
import sys
sys.path.insert(0,str(work))
from searchlib import *

print("native compiler:", shutil.which("g++"), flush=True)
start = time.monotonic()
for idx,p in enumerate(reps):
    target = work/f"root{idx}.pkl"
    if target.exists():
        continue
    root = mask(p)
    d = domain(p)
    clauses = path_clauses(p)
    paircounts = []
    edges = []
    for i,j in combinations(p,2):
        holes = [h for h in cycles(d & ~(N[i]|N[j]|B[i]|B[j]))
                 if not has_clause(h & ~root,clauses)]
        paircounts.append((len(holes),i,j))
        if N[i] & B[j]:
            edges.append((len(holes),i,j,holes))
    m,i,j,holes = min(edges,key=lambda v:v[:3])
    with target.open("xb") as f:
        pickle.dump((p,d,clauses,(i,j),holes,paircounts),f)
    print("C6 type",idx,"domain",d.bit_count(),"minimal P6 clauses by arity",
          sorted(Counter(h.bit_count() for h in clauses).items()),
          "least compatible holes for edge / any pair",m,min(paircounts)[0],
          "seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start > 235:
        break
```
