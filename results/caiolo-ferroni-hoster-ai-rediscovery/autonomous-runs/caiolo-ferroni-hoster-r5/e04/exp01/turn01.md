```python
import tempfile, pathlib
work = pathlib.Path(tempfile.mkdtemp(prefix="chow-cut-"))
lib = work / "experiment.py"
lib.write_text(r'''
import numpy as np
import sympy as sp
from math import gcd
from functools import reduce
from itertools import combinations

class Mat:
    def __init__(self, rank):
        self.rank = np.asarray(rank, dtype=np.int8)
        self.n = n = (len(rank)-1).bit_length()
        self.r = r = int(rank[-1])
        a = np.arange(1<<n, dtype=np.int32)
        cl = a.copy()
        for i in range(n):
            b = 1<<i
            cl |= (rank[a|b] == rank).astype(np.int32)*b
        self.cl = cl
        f = self.f = a[cl == a]
        self.fr = rank[f]
        ix = self.ix = np.full(len(a), -1, np.int32)
        ix[f] = np.arange(len(f))
        self.lev = [np.flatnonzero(self.fr == k) for k in range(r+1)]
        loc = np.empty(len(f), np.int32)
        for level in self.lev:
            loc[level] = np.arange(len(level))
        E = []
        for j in range(n):
            b = 1<<j
            u = cl[f|b]
            diff = u ^ f
            # One edge per cover, labeled by the least element added.
            s = np.flatnonzero((diff & -diff) == b)
            E.append((s, ix[u[s]], np.full(len(s), j, np.int32)))
        s,t,j = (np.concatenate(q) for q in zip(*E))
        self.edges, self.local = [], []
        for k in range(r):
            q = self.fr[s] == k
            self.edges.append((s[q], t[q]))
            self.local.append((loc[s[q]], loc[t[q]], j[q]))
        self.prev_edges = (s,t)
        self._cyclic = None

    def closecut(self, gens):
        if len(set(gens)) != len(gens) or any(
                (u & v) in (u,v) for u,v in combinations(gens,2)):
            return None
        assert all(self.cl[u] == u for u in gens)
        meet = reduce(int.__and__, gens)
        mi = self.ix[meet]
        c = np.zeros(len(self.f), bool)
        for g in gens:
            c |= (self.f & g) == g
        # A modular pair above its meet spans a rank-additive grid of
        # joins of two saturated chains. Closing backwards across its
        # unit squares suffices to force the meet of the original pair.
        while True:
            changed = False
            for k in range(self.r-2, int(self.rank[meet])-1, -1):
                s,t = self.edges[k]
                src = s[c[t] & ~c[s]]
                if len(src) < 2:
                    continue
                add = np.flatnonzero(np.bincount(src) >= 2)
                if len(add):
                    c[add] = True
                    changed = True
            if c[mi]:
                return None
            if not changed:
                break
            for s,t in self.edges:
                c[t[c[s]]] = True
        s,t = self.prev_edges
        mins = c.copy()
        mins[t[c[s]]] = False
        key = tuple(map(int,self.f[mins]))
        assert len(key) >= 2
        return key,c

    def extend(self, c):
        return Mat(np.concatenate((self.rank,
                    self.rank + (~c[self.ix[self.cl]]).astype(np.int8))))

    def gamma(self):
        # The EL-label flag h interpretation in section 6.1 and Thm 4.9:
        # track last label, last step an ascent?, and number of ascents.
        n,r = self.n,self.r
        d = (r-1)//2
        no = np.zeros((1,n+1,d+1), np.int64)
        yes = np.zeros_like(no)
        no[0,n,0] = 1
        for k,(s,t,j) in enumerate(self.local):
            pre = no.cumsum(axis=1)
            both = pre + yes.cumsum(axis=1)
            desc = both[s,-1] - both[s,j]
            sz = (len(self.lev[k+1]), n+1,d+1)
            newno = np.zeros(sz, np.int64)
            newyes = np.zeros_like(newno)
            np.add.at(newno,(t,j),desc)
            if 0 < k < r-1:
                take = j > 0
                np.add.at(newyes[:,:,1:], (t[take],j[take]),
                          pre[s[take],j[take]-1,:-1])
            no,yes = newno,newyes
        return tuple(map(int,(no+yes).sum(axis=(0,1))))

    def cyclic(self):
        if self._cyclic is None:
            c = np.ones(len(self.f), bool)
            for i in range(self.n):
                c &= self.rank[self.f & ~(1<<i)] == self.fr
            self._cyclic = tuple((int(f),int(k)) for f,k in zip(self.f[c],self.fr[c]))
        return self._cyclic

def seed(s):
    n = 9+s
    return Mat(np.array([min(3,(u&15).bit_count())+
              min(3,((u>>4)&15).bit_count())+
              min(s,(u>>8).bit_count()) for u in range(1<<n)],dtype=np.int8))

x = sp.Symbol("t")
def sturm(g):
    p = sp.Poly.from_list(list(reversed(g)),x,domain=sp.QQ)
    sq = p.sqf_part()
    seq = sq.sturm()
    signs = [[sp.sign(q.LC())*(-1)**q.degree() for q in seq],
             [sp.sign(q.eval(0)) for q in seq],
             [sp.sign(q.LC()) for q in seq]]
    def var(ss):
        ss = [j for j in ss if j]
        return sum(a!=b for a,b in zip(ss,ss[1:]))
    return sq.degree(),tuple(var(ss) for ss in signs)

def gaps(g):
    roots = np.roots(g[::-1])
    if not np.all(np.isreal(roots)) or np.any(roots.real >= 0):
        return 0.
    return float(np.min(np.diff(np.sort(np.log(-roots.real)))))

def margins(g,r):
    cuts = ([(-6,1),(-1,1),(-1,4),(-1,16),(0,1)] if r==9
            else [(-2,1),(-1,1),(-1,8),(-1,32),(0,1)])
    return tuple((-1)**i * sum(v*a**j*b**(4-j) for j,v in enumerate(g))
                 for i,(a,b) in enumerate(cuts))

def fullcutcheck(M,c):
    ff = M.f[c]
    for i,a in enumerate(ff):
        bb = ff[:i]
        ii,uu = a&bb,a|bb
        mod = M.rank[a]+M.rank[bb] == M.rank[ii]+M.rank[uu]
        assert np.all(c[M.ix[ii[mod]]])
''')
print("library:",lib.resolve(), flush=True)
exec(lib.read_text())
# The first two generators are complementary lines in each of two
# summands; their defects cannot disappear by taking the set intersection.
for s in (3,4):
    m = seed(s)
    for gen in ((),(0x33,0xcc),(0x333,0xccc)):
        if gen:
            z = m.closecut(gen)
            if z is None:
                print(s,gen,"principal")
                continue
            key,c = z
            fullcutcheck(m,c)
            q = m.extend(c)
        else:
            key,q = (),m
        g = q.gamma()
        print("s",s,"generators",gen,"minimal flats",key,"flats",len(q.f),
              "G",g,"Sturm",sturm(g),"gap",gaps(g),"cut margins",margins(g,q.r),
              flush=True)
```
