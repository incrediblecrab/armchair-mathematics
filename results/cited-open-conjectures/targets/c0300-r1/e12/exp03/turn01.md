```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import time
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, zip_longest
from math import gcd, lcm
import operator
import networkx as nx
import numpy as np
from scipy import sparse
from scipy.linalg import qr
from scipy.optimize import linprog

start = time.monotonic()
J = [s for s in range(1024)
     if not (s & (s << 1)) and not (s & 1 and s & 512)]
assert len(J) == 123
bits = np.array([[(s >> i) & 1 for i in range(10)] for s in J], dtype=int)
powers = 2 ** np.arange(5)

def cycle(n):
    return [(i, (i + 1) % n) for i in range(n)]

def patch(n, edges, ports):
    g = nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from(edges)
    assert set(ports) == {v for v in g if g.degree(v) == 2}
    comp = nx.complement(g)
    sets = []
    for k in range(32):
        forbidden = {v for j, v in enumerate(ports) if k >> j & 1}
        sets.append(sorted(sum(1 << v for v in I)
                           for I in nx.find_cliques(comp.subgraph(set(g) - forbidden))))
    return n, edges, ports, sets

P = patch(11, cycle(5) + [(4,5),(5,6),(6,0),(6,7),(7,8),(8,1),
                          (8,9),(9,10),(10,2)], (3,5,7,9,10))
D = patch(15, cycle(10) + [(10+i,10+(i+1)%5) for i in range(5)]
          + [(10+i,2*i+1) for i in range(5)], (0,2,4,6,8))
closed = nx.Graph(D[1])
closed.add_edges_from((15+i,15+(i+1)%5) for i in range(5))
closed.add_edges_from((15+i,2*i) for i in range(5))
assert nx.is_isomorphic(closed, nx.dodecahedral_graph())

def dihedral(x):
    return [tuple(x[(a+d*i)%5] for i in range(5))
            for d in (1,-1) for a in range(5)]

def complement(x):
    return tuple(i for i in range(10) if i not in x)

def normalize(x, y, kind):
    for d in (1,-1):
        a = tuple(d*(v-x[0]) % 10 for v in x)
        if a == tuple(sorted(a)):
            b = tuple(d*(v-x[0]) % 10 for v in y)
            return a, b if kind == "PP" else tuple(sorted(b))
    raise AssertionError("nonfacial port order")

def examples(kind, positions):
    return list(dict.fromkeys(normalize(x,y,kind) for x in dihedral(positions)
                              for y in dihedral(complement(positions))))

class Family:
    def __init__(self, kind, other, seed):
        self.kind, self.other = kind, other
        self.n = n = 21 + other[0]
        self.seed = examples(kind, seed)
        self.alt = examples(kind, (0,2,4,6,8))
        self.base_edges = cycle(10)
        rr, cc, vv, self.local = [], [], [], []
        for side, (p, off) in enumerate(((P,10),(other,21))):
            self.base_edges += [(a+off,b+off) for a,b in p[1]]
            for k, masks in enumerate(p[3]):
                for mask in masks:
                    r = len(self.local)
                    self.local.append((side,k,mask << off))
                    for i in range(p[0]):
                        if mask >> i & 1:
                            rr.append(r); cc.append(off+i); vv.append(1)
                    rr.append(r); cc.append(n+32*side+k); vv.append(-1)
        self.patchrows = sparse.csr_matrix((vv,(rr,cc)), shape=(len(self.local),n+64))
        self.b = np.r_[np.ones(123), np.zeros(len(self.local))]
        self.c = np.r_[-np.ones(n), np.zeros(64)]
        self.groups, self.ids, self.reps = defaultdict(list), {}, []
        self.seedids, self.altids = set(), set()
        allparams = []
        for rest in combinations(range(1,10),4):
            x = (0,) + rest
            ys = dihedral(complement(x)) if kind == "PP" else [complement(x)]
            allparams.extend((x,y) for y in ys)
        for xy in dict.fromkeys(self.seed + self.alt + allparams):
            x,y = xy
            edges = self.base_edges + [(v+10,i) for v,i in zip(P[2],x)]
            edges += [(v+21,i) for v,i in zip(other[2],y)]
            g = nx.Graph(edges)
            a = nx.to_numpy_array(g, nodelist=range(n), dtype=np.int64)
            t = a
            ds = []
            for length in range(2,15):
                t = t @ a
                if length >= 4:
                    ds.append(t.diagonal().tolist())
            colors = list(zip(*ds))
            for i,col in enumerate(colors):
                g.nodes[i]["walks"] = col
            key = tuple(sorted(colors))
            for j,h in self.groups[key]:
                if nx.is_isomorphic(g,h,node_match=operator.eq):
                    break
            else:
                j = len(self.reps)
                assert len(g) == n and all(g.degree(v) == 3 for v in g)
                assert not any(nx.triangles(g).values()) and nx.check_planarity(g)[0]
                self.reps.append((x,y,edges))
                self.groups[key].append((j,g))
            self.ids[xy] = j
        self.seedids.update(self.ids[xy] for xy in self.seed)
        self.altids.update(self.ids[xy] for xy in self.alt)
        self.results = {}
        print(kind, "normalized presentations", len(self.ids), "unmarked isomorphism classes",
              len(self.reps), "seed classes", len(self.seedids), flush=True)

def integers(values):
    den = lcm(*(v.denominator for v in values))
    nums = [v.numerator*(den//v.denominator) for v in values]
    div = gcd(*nums) or 1
    return [v//div for v in nums]

def basic(M, rhs, x):
    import sympy as sp
    support = np.flatnonzero(x > 1e-10)
    tight = np.flatnonzero(np.abs(M @ x - rhs) < 1e-7)
    a = M[tight][:,support].toarray().astype(int)
    ix = qr(a.T.astype(float), pivoting=True, mode="economic")[2][:len(support)]
    mat = sp.Matrix(a[ix].tolist()).to_DM()
    b = sp.Matrix(rhs[tight[ix]].astype(int).tolist()).to_DM()
    u, d = mat.solve_den(b)
    ans = [Fraction(0)] * len(x)
    for i, v in zip(support,u.to_Matrix()):
        ans[i] = Fraction(int(v),int(d))
    return ans

def optimize(f, j):
    x,y,edges = f.reps[j]
    n = f.n
    kl, kr = (bits[:,a] @ powers for a in (x,y))
    kr, kl = kr.tolist(), kl.tolist()
    r = np.arange(123)
    ext = sparse.csr_matrix((np.ones(246),(np.r_[r,r],np.r_[kl,np.array(kr)+32])),
                            shape=(123,64))
    beltrows = sparse.hstack((bits,sparse.csr_matrix((123,n-10)),ext))
    M = sparse.vstack((beltrows,f.patchrows),format="csr")
    sol = linprog(f.c,A_ub=M,b_ub=f.b,bounds=(0,None),method="highs-ds")
    assert sol.success, sol.message
    dual = -sol.ineqlin.marginals
    active = np.flatnonzero(dual > 1e-10)
    alpha = max(s.bit_count() + max(map(int.bit_count,P[3][a]))
                + max(map(int.bit_count,f.other[3][b])) for s,a,b in zip(J,kl,kr))
    for lim in (10000, 1000000, None):
        if lim:
            w = integers([Fraction(float(v)).limit_denominator(lim) for v in sol.x[:n]])
            z = integers([Fraction(float(dual[i])).limit_denominator(lim) for i in active])
        else:
            w = integers(basic(M,f.b,sol.x)[:n])
            exact = basic(M.T.tocsr(),-f.c,dual)
            z = integers([exact[i] for i in active])
        if min(w+z) < 0 or not sum(w):
            continue
        def weight(s,off):
            return sum(w[off+i] for i in range(s.bit_length()) if s >> i & 1)
        tables = [[max(weight(s,off) for s in row) for row in p[3]]
                  for p,off in ((P,10),(f.other,21))]
        branches = [weight(s,0)+tables[0][a]+tables[1][b] for s,a,b in zip(J,kl,kr)]
        A, W = max(branches), sum(w)
        belt = [0]*123
        pools = defaultdict(list)
        for i,v in zip(active,z):
            if not v:
                continue
            if i < 123:
                belt[i] = v
            else:
                side,k,s = f.local[i-123]
                pools[side,k].append([s,v])
        ok = True
        for side,ks in enumerate((kl,kr)):
            for k in range(32):
                missing = sum(v for a,v in zip(ks,belt) if a == k)
                missing -= sum(v for _,v in pools[side,k])
                if missing < 0:
                    ok = False
                elif missing:
                    pools[side,k].append([0,missing])
        if not ok:
            continue
        law = Counter()
        for i,v in enumerate(belt):
            left,right = pools[0,kl[i]],pools[1,kr[i]]
            while v:
                h = min(v,left[-1][1],right[-1][1])
                law[J[i] | left[-1][0] | right[-1][0]] += h
                v -= h
                for pool in (left,right):
                    pool[-1][1] -= h
                    if not pool[-1][1]:
                        pool.pop()
        assert all(not ((s >> a & 1) and (s >> b & 1))
                   for s in law for a,b in edges)
        div = gcd(*law.values())
        law = {s:v//div for s,v in law.items()}
        mass = sum(law.values())
        cover = min(sum(v for s,v in law.items() if s >> i & 1) for i in range(n))
        if cover and W*cover == A*mass:
            return (Fraction(W,A),alpha,W,A,w,dict(sorted(Counter(branches).items())),
                    mass,cover,sorted(law.items()))
    raise ArithmeticError(("no matching exact certificates",f.kind,x,y))

fs = [Family("PP",P,(0,1,3,6,8)), Family("PD",D,(0,1,4,6,8))]
for pair in zip_longest(*(range(len(f.reps)) for f in fs)):
    if time.monotonic()-start > 268:
        break
    for f,j in zip(fs,pair):
        if j is None:
            continue
        ans = optimize(f,j)
        f.results[j] = ans
        if ans[0] > Fraction(8,3):
            print("COUNTEREXAMPLE", f.kind, f.reps[j][:2], "chi,alpha,W,A,w,"
                  "123-branch histogram,mass,cover,law",ans,flush=True)
            raise SystemExit
for f in fs:
    def histogram(ids):
        return dict(sorted(Counter(str(f.results[j][0]) for j in ids if j in f.results).items()))
    print(f.kind,"exactly certified",len(f.results),"of",len(f.reps),
          "chi histogram",histogram(f.results),"seed histogram",histogram(f.seedids),
          "alternating histogram",histogram(f.altids))
    if f.results:
        best = max(f.results,key=lambda j:f.results[j][0])
        for j in dict.fromkeys((f.ids[f.seed[0]],best)):
            if j in f.results:
                print(f.kind,"ports-to-belt tuples",f.reps[j][:2],
                      "chi,alpha,W,A,w,123-branch histogram,mass,cover,(set mask,multiplicity)",
                      f.results[j])
print("seconds",round(time.monotonic()-start,2))
```
