```python
from pathlib import Path
import json, time, itertools, collections
import numpy as np

P = Path("/tmp/ico-branch-2eem2gdw")
data = json.loads((P/"cases.json").read_text())
(P/"colorlib.py").write_text(r'''
from itertools import combinations
from pysat.solvers import Solver

class Color:
    # Each edge is (terminal u, terminal v, index of its base edge).
    # All lifts of a base edge share the same length and relaxation flag.
    def __init__(self, n, edges, lens):
        self.edges, self.lens = edges, lens
        self.s = Solver(name="g4")
        add = self.s.add_clause
        self.nvar = 0
        def var():
            self.nvar += 1
            return self.nvar
        self.x = x = [[var() for c in range(7)] for v in range(n)]
        self.flags = [var() for _ in lens]
        self.fi = {v:i for i,v in enumerate(self.flags)}
        for row in x:
            for a in combinations(row,4): add([-v for v in a])
            for a in combinations(row,5): add(list(a))
        for c in range(7):
            add([x[0][c] if c<3 else -x[0][c]])
        # Sort the 7 color incidence columns lexicographically.
        for c in range(6):
            eq = var()
            add([eq])
            for row in x:
                a,b = row[c:c+2]
                add([-eq,a,-b])
                ne = var()
                add([-eq,a,b,ne])
                add([-eq,-a,-b,ne])
                eq = ne
        for u,v,i in edges:
            l = lens[i]
            ys = []
            for a,b in zip(x[u],x[v]):
                y = var()
                ys.append(y)
                add([-a, -b if l%2 else b, y])
            for extra in (0,1):
                q = l//2+extra
                if q>=3: continue
                pre = [] if extra else [-self.flags[i]]
                for a in combinations(ys,q+1):
                    add(pre+[-v for v in a])
    def test(self, mask, budget):
        strict = [v for i,v in enumerate(self.flags) if not (mask>>i)&1]
        self.s.conf_budget(budget)
        ok = self.s.solve_limited(assumptions=strict)
        if ok is None: return None,None
        if not ok:
            return False,sum(1<<self.fi[v] for v in self.s.get_core())
        model = set(self.s.get_model())
        a = [sum(1<<c for c,v in enumerate(row) if v in model) for row in self.x]
        assert all(m.bit_count()==3 for m in a)
        need = 0
        for u,v,i in self.edges:
            l = self.lens[i]
            r = (a[u]&a[v]).bit_count()
            d = r if l%2 else 3-r
            assert d <= l//2+((mask>>i)&1)
            if d > l//2: need |= 1<<i
        assert need & ~mask == 0
        return True,(need,a)

def iterbits(m):
    while m:
        b = m&-m
        yield b
        m ^= b

def shrink(S, ok, result, budget=180):
    full = (1<<len(S.flags))-1
    cur = result[0] if ok else result
    for bit in list(iterbits(cur)):
        if not cur&bit: continue
        mask = cur^bit
        val,new = S.test(mask if ok else full^mask,budget)
        if val is ok:
            result = new
            cur = new[0] if ok else new
    return result
''')
import sys
sys.path.insert(0,str(P))
from colorlib import Color, shrink

E,L = data["E"],data["L"]
S = Color(12, [(u,v,i) for i,(u,v) in enumerate(E)], L)
profiles = data["repairs"]
two = {r for f,s,h in data["cases"] if len(s)==1 for r in profiles[h]}
four = {r for f,s,h in data["cases"] if len(s)==2 for r in profiles[h]}
masks = np.array(sorted(two|four,key=lambda m:(m.bit_count(),m)),dtype=np.uint32)
state = np.zeros(len(masks),dtype=np.int8)
sat,unsat = {},set()
start = time.monotonic()
calls = collections.Counter()
for j,m in enumerate(masks):
    if time.monotonic()-start>235: break
    if state[j]: continue
    mask = int(m)
    ok,ans = S.test(mask,1600)
    calls[str(ok)] += 1
    if ok is None: continue
    ans = shrink(S,ok,ans)
    if ok:
        need,col = ans
        sat[need] = col
        hit = (masks & need)==need
        assert not np.any(state[hit]==-1)
        state[hit]=1
    else:
        unsat.add(ans)
        hit = (masks & ans)==0
        assert not np.any(state[hit]==1)
        state[hit]=-1
(P/"base.json").write_text(json.dumps([sat,sorted(unsat)]))
status = dict(zip(map(int,masks),map(int,state)))
print("base repair universe",len(masks),"SAT calls",calls,"seconds",round(time.monotonic()-start,1))
print("exact verified upper-bound colorings",len(sat),"integral UNSAT cores",len(unsat))
for d,group in ((2,two),(4,four)):
    print(d,"sheets; base status (+1 pullback, -1 no integral coloring, 0 undecided)",
          sorted(collections.Counter(status[m] for m in group).items()))
    count = collections.Counter()
    for f,s,h in data["cases"]:
        if 2**len(s)==d: count.update(status[m] for m in profiles[h])
    print("case/repair counts",sorted(count.items()))
print("first base certificate (necessary repair bits, terminal color masks):",next(iter(sat.items()),None))
```
