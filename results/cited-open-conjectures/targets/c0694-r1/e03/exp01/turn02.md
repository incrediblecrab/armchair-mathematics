```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="pinned16_", dir=".")).resolve()
module = r'''
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import factorial, prod
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

N = 16
I = bytes(range(N))
T = tuple(combinations(range(N),2))

class Quotient:
    def __init__(self,k):
        self.k = k
        cycles = [list(range(5))] if k==5 else [list(range(4)),[4,5]]
        c = bytearray(I)
        for cyc in cycles:
            for a,b in zip(cyc,cyc[1:]+cyc[:1]):
                c[a] = b
        self.c = bytes(c)
        from itertools import product
        self.R = []
        for shifts in product(*(range(len(cyc)) for cyc in cycles)):
            r = list(range(k))
            for cyc,h in zip(cycles,shifts):
                for i,a in enumerate(cyc):
                    r[a] = cyc[(i+h)%len(cyc)]
            inv = sorted(range(k),key=r.__getitem__)
            self.R.append((r,inv))
        self.rep, self.sz = {}, {}
        self.ident = self.key(I)
        self.second = self.key(self.c)
        self.assertpins()

    def assertpins(self):
        assert self.sz[self.ident] == self.sz[self.second] == 1

    @lru_cache(maxsize=250000)
    def markkey(self,raw):
        variants = {bytes(16*r[raw[j]>>4]+(raw[j]&15) for j in inv)
                    for r,inv in self.R}
        return min(variants),len(variants)

    def key(self,g):
        k = self.k
        used = (1<<k)-1
        raw = bytearray()
        for a in range(k):
            j = g[a]
            d = 0
            while j >= k:
                used |= 1<<j
                d += 1
                j = g[j]
            raw.append(16*j+d)
        v,h = self.markkey(bytes(raw))
        cyc = []
        un = 65535 ^ used
        while un:
            flag = un & -un
            a = flag.bit_length()-1
            j = a
            d = 0
            while True:
                un ^= 1<<j
                d += 1
                j = g[j]
                if j == a:
                    break
            cyc.append(d)
        cyc.sort()
        key = v+bytes(cyc)
        if key not in self.rep:
            self.rep[key] = bytes(g)
            self.sz[key] = h*factorial(16-k)//prod(
                a**m*factorial(m) for a,m in Counter(cyc).items())
        return key

    @lru_cache(maxsize=None)
    def moves(self,v):
        arr = bytearray(self.rep[v])
        hits = Counter()
        for i,j in T:
            arr[i],arr[j] = arr[j],arr[i]
            hits[self.key(arr)] += 1
            arr[i],arr[j] = arr[j],arr[i]
        return hits

    def translate(self,v):
        return self.key(bytes(self.c[i] for i in self.rep[v]))

    def layers(self,d):
        layers = [{self.ident}]
        seen = set(layers[0])
        for h in range(d):
            nxt = {u for v in layers[-1] for u in self.moves(v)}-seen
            layers.append(nxt)
            seen.update(nxt)
        return layers

    def rowmodel(self,rows):
        keys = sorted(rows)
        eq = []
        for v in keys:
            e = {}
            for u,m in self.moves(v).items():
                a,r = divmod(self.sz[v]*m,self.sz[u])
                assert not r and 0<a<=120
                e[u] = a
            assert sum(a*self.sz[u] for u,a in e.items()) == 120*self.sz[v]
            eq.append(e)
        cols = sorted(set().union(*(e.keys() for e in eq)))
        pos = {u:j for j,u in enumerate(cols)}
        ri=[]; ci=[]; dat=[]
        for i,e in enumerate(eq):
            for u,a in e.items():
                ri.append(i);ci.append(pos[u]);dat.append(a)
        mat=coo_matrix((np.array(dat,dtype=np.int64),(ri,ci)),
                       shape=(len(keys),len(cols))).tocsr()
        rhs = np.array([self.sz[v] for v in keys],dtype=np.int64)
        lo=np.zeros(len(cols),dtype=np.int64)
        hi=np.array([self.sz[u] for u in cols],dtype=np.int64)
        for j,u in enumerate(cols):
            if u in (self.ident,self.second):
                lo[j]=hi[j]=1
            elif any(sum(a!=b for a,b in zip(self.rep[u],p))<5 for p in (I,self.c)):
                hi[j]=0
        return mat,rhs,lo,hi,keys,cols

    def solve(self,rows,seconds=25):
        mat,b,lo,hi,keys,cols=self.rowmodel(rows)
        print("rows, columns, nonzeros, pins, forbidden:",
              *mat.shape,mat.nnz,sum(lo),sum(hi==0),flush=True)
        res=milp(np.zeros(len(cols)),integrality=np.ones(len(cols)),
                 bounds=Bounds(lo,hi),constraints=LinearConstraint(mat,b,b),
                 options={"time_limit":seconds,"mip_rel_gap":0})
        if res.x is None:
            print("No certified result:",res.message,flush=True)
            return
        x=np.rint(res.x).astype(np.int64)
        assert np.all(x>=lo) and np.all(x<=hi) and np.array_equal(mat@x,b)
        print("EXACT feasible for these rows; nonzero columns",sum(x!=0),
              "maximum count",max(x),flush=True)
'''
(work/"orbit16.py").write_text(module)
print("reusable module:",work,flush=True)
exec(module)
for k in (5,6):
    q=Quotient(k)
    layers=q.layers(3)
    odd=layers[1]|layers[3]
    rows=odd|{q.translate(v) for v in odd}
    print("branch",k,"Cayley shells 0-3 about identity:",list(map(len,layers)),
          "odd rows common to both balls:",2*len(odd)-len(rows),flush=True)
    q.solve(rows,40)
```
