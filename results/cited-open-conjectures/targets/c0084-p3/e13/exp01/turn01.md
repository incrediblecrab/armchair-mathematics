```python
from collections import Counter, defaultdict
from functools import cache
from time import monotonic

class Group:
    def __init__(self, bond=None):
        self.B = [[-2 if i == j else int((i-j) % 2 == 1)
                   for j in range(4)] for i in range(4)]
        if bond is not None:
            i,j = bond
            self.B[i][j] = self.B[j][i] = 2
        # Dynkin labels of v^{-1} rho, where rho has all four labels 1.
        # rho is regular dominant; a negative label is a right descent.
        e = (1,1,1,1)
        self.p = [e]
        self.ids = {e:0}
        self.adj = [[-1]*4]
        self.h = [0]
        self.parent = [None]
        self.down = [()]

    def step(self, v, s):
        t = self.adj[v][s]
        if t != -1:
            return t
        p = self.p[v]
        k = p[s]
        b = self.B[s]
        q = (p[0]+k*b[0],p[1]+k*b[1],p[2]+k*b[2],p[3]+k*b[3])
        t = self.ids.get(q)
        if t is None:
            assert k != 0
            t = len(self.p)
            self.ids[q] = t
            self.p.append(q)
            self.h.append(self.h[v] + (1 if k > 0 else -1))
            self.adj.append([-1]*4)
            self.parent.append((v,s) if k > 0 else None)
            self.down.append(None)
        self.adj[t][s] = v
        self.adj[v][s] = t
        if k < 0 and self.parent[v] is None:
            self.parent[v] = (t,s)
        return t

    def par(self,v):
        if self.parent[v] is None:
            self.step(v,next(s for s in range(4) if self.p[v][s]<0))
        return self.parent[v]

    def word(self,v):
        a = []
        while v:
            v,s = self.par(v)
            a.append(s)
        return tuple(reversed(a))

    def desc_neighbors(self,v):
        a = self.down[v]
        if a is None:
            u,s = self.par(v)
            # Delete any letter of word(u)s, without requiring the result
            # to be reduced. Strong exchange gives distinct lower neighbors.
            a = (u,) + tuple(self.step(t,s) for t in self.desc_neighbors(u))
            assert len(a) == len(set(a)) == self.h[v]
            self.down[v] = a
        return a

    def evaluate(self,word):
        v = 0
        for s in word:
            v = self.step(v,s)
        return v

    def maximal(self,v):
        return self.p[v][1]<0 and self.p[v][3]<0

def screen(g,w):
    V = {0}
    for s in g.word(w):
        V.update([g.step(v,s) for v in V])
    h = g.h[w]
    degree = {v:g.h[v] for v in V}
    for v in V:
        for u in g.desc_neighbors(v):
            degree[u] += 1
    assert min(degree.values()) >= h and degree[w] == h
    witness = {v:v for v in V if degree[v]>h}
    detectors = defaultdict(list)
    for v in sorted(V,key=g.h.__getitem__,reverse=True):
        if v not in witness:
            continue
        z = witness[v]
        eligible_positive = degree[v]>h and g.maximal(v)
        for u in g.down[v]:
            if u not in witness:
                witness[u] = z
            if eligible_positive and degree[u]==h and g.maximal(u):
                detectors[u].append(v)
    return degree,witness,detectors

def from_window(g,window):
    a,b,c,d = window
    rev = []
    while (a,b,c,d)!=(1,2,3,4):
        if d>a+4:
            a,d = d-4,a+4
            rev.append(0)
        elif a>b:
            a,b = b,a
            rev.append(1)
        elif b>c:
            b,c = c,b
            rev.append(2)
        else:
            assert c>d
            c,d = d,c
            rev.append(3)
    return g.evaluate(reversed(rev))

def wordstr(g,v):
    return ''.join(map(str,g.word(v))) or 'e'

def certificate(g,w,x,z,d):
    eligible = sorted((g.h[y]-g.h[x],wordstr(g,y),d[y])
                      for y in d if g.maximal(y) and x in g.down[y])
    return dict(w=wordstr(g,w),x=wordstr(g,x),z=wordstr(g,z),
                interval=len(d),degrees=(d[w],d[x],d[z]),eligible=eligible)

base = Group()
front = [0]
seed = defaultdict(list)
base_stats = Counter()
for h in range(19):
    nxt = set()
    for w in front:
        if h<18:
            for s,k in enumerate(base.p[w]):
                if k>0:
                    nxt.add(base.step(w,s))
        if not (base.maximal(w) and base.p[w][0]>0 and base.p[w][2]>0
                and len(set(base.word(w)))==4):
            continue
        base_stats['tops'] += 1
        d,Z,D = screen(base,w)
        for x in d:
            if not base.maximal(x):
                continue
            base_stats['pairs'] += 1
            if d[x]!=h:
                continue
            base_stats['zero'] += 1
            if x not in Z:
                continue
            base_stats['decisive'] += 1
            assert D[x]
            if all(base.h[y]>base.h[x]+1 for y in D[x]):
                seed[w].append(x)
    front = sorted(nxt)
w0 = from_window(base,(-3,-4,18,-1))
x0 = from_window(base,(1,-2,7,4))
assert x0 in seed[w0]
d,Z,D = screen(base,w0)
print("Affine control",dict(base_stats),"seed tops/pairs",
      len(seed),sum(map(len,seed.values())),
      "prescribed (interval, lengths w/x, degrees x/detector)",
      (len(d),base.h[w0],base.h[x0],d[x0],[d[y] for y in D[x0]]),flush=True)

def experiment(bond):
    g = Group(bond)
    @cache
    def lifts(v):
        if not v:
            return frozenset([0])
        return frozenset(g.step(t,s) for s,k in enumerate(base.p[v]) if k<0
                         for t in lifts(base.step(v,s)))
    total = Counter()
    shortest = Counter()
    prescribed = Counter()
    example = None
    failures = 0
    start = monotonic()
    for a in [w0]+sorted(set(seed)-{w0},key=lambda v:(base.h[v],v)):
        alltop = lifts(a)
        total['distinct_top_lifts'] += len(alltop)
        if a==w0:
            shortest['distinct_top_lifts'] = len(alltop)
            prescribed['distinct_x_lifts'] = len(lifts(x0))
            prescribed['maximal_x_lifts'] = sum(map(g.maximal,lifts(x0)))
        for w in sorted(alltop):
            h = g.h[w]
            assert h == base.h[a]
            if not g.maximal(w):
                continue
            d,Z,D = screen(g,w)
            c = Counter(tops=1,interval_vertices=len(d))
            starts = set().union(*(lifts(v) for v in seed[a]))
            first = sorted(x for x in starts if x in d and g.maximal(x))
            rest = (x for x in d if x not in starts and g.maximal(x))
            for part,it in (('seed',first),('other',rest)):
                for x in it:
                    c['pairs'] += 1
                    target = part=='seed' and a==w0 and x in lifts(x0)
                    if part=='seed':
                        c['seed_pairs'] += 1
                    if target:
                        prescribed['comparable_maximal_pairs'] += 1
                    if d[x]!=h:
                        if target:
                            prescribed['positive_at_start'] += 1
                        continue
                    c['zero'] += 1
                    if x not in Z:
                        if target:
                            prescribed['zero_no_witness'] += 1
                        continue
                    c['decisive'] += 1
                    if part=='seed':
                        c['seed_decisive'] += 1
                    ds = D.get(x,())
                    if target:
                        prescribed['decisive'] += 1
                    if len(ds)==1:
                        c['unique'] += 1
                    if ds and all(g.h[y]>g.h[x]+1 for y in ds):
                        c['noncover_only'] += 1
                        if target:
                            prescribed['noncover_only'] += 1
                    if not ds:
                        failures += 1
                        c['failures'] += 1
                        if failures<=3:
                            print("FAILURE",bond,certificate(g,w,x,Z[x],d),flush=True)
                    elif target and example is None:
                        example = certificate(g,w,x,ds[0],d)
            total.update(c)
            if a==w0:
                shortest.update(c)
        if a==w0:
            print("FIRST",bond,dict(shortest),"prescribed",dict(prescribed),
                  "sample",example,flush=True)
    print("ALL",bond,dict(total),"seconds",round(monotonic()-start,1),flush=True)

for bond in [(0,1),(1,2),(2,3),(0,3),(0,2)]:
    experiment(bond)
```
