```python
from pathlib import Path
from tempfile import mkdtemp
from random import Random
from math import gcd, lcm
from fractions import Fraction
from collections import Counter
from itertools import combinations
from sympy.combinatorics import Permutation, PermutationGroup

work = Path(mkdtemp(prefix="derangement224-", dir="."))
print("Task artifact directory:", work, flush=True)
src = r'''
from math import gcd, lcm
from random import Random
from fractions import Fraction
from sympy.combinatorics import Permutation, PermutationGroup

class CyclicTable:
    def __init__(self, group):
        self.G = group
        self.n = n = group.degree
        self.size = group.order()
        self.rows = []
        self.total = 0
        self.small = n <= 256
        self.id = self.pack(range(n))

    def pack(self, p):
        return bytes(list(p) + list(range(self.n, 256))) if self.small else tuple(p)

    def compose(self, p, q):
        return p.translate(q) if self.small else tuple(q[i] for i in p)

    def cycles(self, x):
        seen = set()
        cycles = []
        for i in range(self.n):
            if i not in seen:
                j, c = i, []
                while j not in seen:
                    seen.add(j)
                    c.append(j)
                    j = x[j]
                cycles.append(c)
        return sorted(cycles, key=lambda c: -len(c))

    def power(self, cycles, k):
        a = list(range(self.n))
        for c in cycles:
            for j, v in enumerate(c):
                a[v] = c[(j+k) % len(c)]
        return self.pack(a)

    def chain(self, x, cycles):
        pts = [v for c in cycles for v in c]
        b, strong = self.G.schreier_sims_incremental(base=pts[:8])
        gs = [self.pack(p.array_form) for p in strong]
        layers = []
        prev = {v: c[j-1] for c in cycles for j,v in enumerate(c)}
        lens = {v:len(c) for c in cycles for v in c}
        fixed = set()
        for v in b:
            tr = {v:self.id}
            queue = [v]
            for a in queue:
                for s in gs:
                    z = s[a]
                    if z not in tr:
                        tr[z] = self.compose(tr[a], s)
                        queue.append(z)
            layers.append((v, prev[v] if prev[v] in fixed else None, lens[v], tr))
            fixed.add(v)
            gs = [s for s in gs if s[v] == v]
        assert all(g == self.id for g in gs)
        from math import prod
        assert prod(len(tr) for _,_,_,tr in layers) == self.size
        return layers

    def transport(self, row, y, ycycles, first=False):
        x, layers = row["x"], row["chain"]
        lens = {v:len(c) for c in ycycles for v in c}
        def go(i, r):
            if i == len(layers):
                return int(self.compose(x, r) == self.compose(r, y))
            a, prev, length, tr = layers[i]
            forced = y[r[prev]] if prev is not None else -1
            count = 0
            for z,t in tr.items():
                dest = r[z]
                if (dest != forced if prev is not None else lens[dest] != length):
                    continue
                count += go(i+1, r if z == a else self.compose(t,r))
                if first and count:
                    return 1
            return count
        return go(0,self.id)

    def accept(self, x):
        cycles = self.cycles(x)
        shape = tuple(sorted(map(len,cycles)))
        order = lcm(*shape)
        if order == 1:
            if any(r["order"] == 1 for r in self.rows):
                return
            row = dict(x=x, order=1, shape=shape, C=self.size, N=self.size, mass=1)
        else:
            units = [k for k in range(1,order) if gcd(k,order)==1]
            for r in self.rows:
                if r["shape"] != shape:
                    continue
                # Powers in the same N_G(<x>)-orbit need only one test.
                for k in r["unit_reps"]:
                    if self.transport(r, self.power(cycles,k), cycles, first=True):
                        return
            row = dict(x=x, order=order, shape=shape, chain=self.chain(x,cycles))
            C = self.transport(row,x,cycles)
            assert C and self.size%C == 0
            aut = [k for k in units if k==1 or
                   self.transport(row,self.power(cycles,k), cycles,first=True)]
            assert set(k*h%order for k in aut for h in aut)==set(aut)
            todo, reps = set(units), []
            while todo:
                k = min(todo)
                reps.append(k)
                todo -= {k*h%order for h in aut}
            N = C*len(aut)
            assert self.size % N == 0
            row.update(C=C,N=N,unit_reps=reps,mass=(self.size//N)*len(units))
        self.rows.append(row)
        self.total += row["mass"]
        assert self.total <= self.size
        from collections import Counter
        print("cyclic",len(self.rows),"order,C,N,count",order,row["C"],row["N"],row["mass"],
              "cycles",sorted(Counter(shape).items()),"unaccounted",self.size-self.total,flush=True)

    def complete(self, seed):
        rng = Random(seed)
        self.accept(self.id)
        for step in range(6000):
            p = self.G.coset_unrank(rng.randrange(self.size))
            c = self.cycles(self.pack(p.array_form))
            m = lcm(*(len(a) for a in c))
            for k in range(1,m):
                if m%k == 0:
                    self.accept(self.power(c,k))
                    if self.total==self.size:
                        return
        raise RuntimeError(("incomplete cyclic class sum",self.total,self.size))
'''
(work/"cyclic.py").write_text(src)
exec(src)
a=[28,33,23,78,71,90,57,84,26,20,61,35,6,43,14,65,12,45,50,15,29,8,0,16,58,86,53,17,96,94,92,55,88,54,21,4,48,47,77,75,74,79,2,3,64,68,81,62,44,52,46,9,66,10,51,11,80,89,95,63,85,69,5,67,70,18,1,82,91,83,97,22,30,7,13,24,34,19,37,38,39,41,25,98,42,56,27,31,60,73,40,59,36,72,49,32,87,99,76,93]
b=[37,16,38,54,52,22,7,55,62,24,13,17,93,34,88,19,85,69,3,30,63,44,56,72,67,45,83,64,21,0,43,12,5,66,92,60,11,84,77,51,15,47,58,70,82,59,50,91,28,41,87,36,33,97,90,99,25,98,49,20,9,73,75,65,18,80,48,53,6,96,46,1,27,39,95,81,35,32,10,61,8,94,29,4,74,42,71,86,76,2,79,40,68,26,89,31,57,14,23,78]
G=PermutationGroup(Permutation(a),Permutation(b))
T=CyclicTable(G)
assert T.size==44352000
T.complete(224)
import json
(work/"hs.json").write_text(json.dumps({"gens":[a,b],"rows":[
    [r["order"],r["C"],r["N"],r["mass"],list(r["x"][:100])] for r in T.rows]}))
mass=Counter()
for r in T.rows:
    mass[r["order"]]+=r["mass"]
print("HS order masses",[(k,str(Fraction(v,T.size))) for k,v in sorted(mass.items())])
for k in (3,5,7,11,21,55,77):
    d=sum(v for m,v in mass.items() if gcd(m,k)>1)
    print("If gcd(|H|,",k,")=1: D >=",d,"delta >=",Fraction(d,T.size),
          "margin >=",325*d-89*T.size)
```
