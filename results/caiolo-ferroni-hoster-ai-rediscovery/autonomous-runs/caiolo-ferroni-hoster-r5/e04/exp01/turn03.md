```python
# Self-contained: no files or interpreter state needed from earlier runs.
import time, random, math
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations, combinations_with_replacement, product
import numpy as np
import sympy as sp
import networkx as nx

class Mat:
    def __init__(self, rank):
        self.R = R = np.asarray(rank, dtype=np.int8)
        self.n = n = (len(R)-1).bit_length()
        self.r = r = int(R[-1])
        a = np.arange(len(R), dtype=np.int32)
        cl = a.copy()
        for i in range(n):
            b = 1 << i
            cl |= (R[a | b] == R).astype(np.int32)*b
        self.cl = cl
        self.f = f = a[cl == a]
        self.fr = fr = R[f]
        ix = self.ix = np.full(len(a), -1, np.int32)
        ix[f] = np.arange(len(f))
        self.lev = [np.flatnonzero(fr == k) for k in range(r+1)]
        loc = np.empty(len(f), np.int32)
        for level in self.lev:
            loc[level] = np.arange(len(level))
        E = []
        for j in range(n):
            b = 1 << j
            u = cl[f | b]
            diff = u ^ f
            s = np.flatnonzero((diff & -diff) == b)
            E.append((s, ix[u[s]], np.full(len(s), j, np.int32)))
        s,t,j = (np.concatenate(z) for z in zip(*E))
        self.edges, self.local = [], []
        for k in range(r):
            q = fr[s] == k
            ss,tt,jj = s[q],t[q],j[q]
            self.edges.append((ss,tt))
            self.local.append((loc[ss],loc[tt],jj))
        self.all_edges = s,t

    def closecut(self, gen):
        meet = reduce(int.__and__,gen)
        c = np.zeros(len(self.f), bool)
        for g in gen:
            c |= (self.f & g) == g
        # A modular pair above its meet gives a grid of joins of chains;
        # backward unit squares force its meet. Each square used here is
        # itself modular (distinct covers of one flat in a geometric lattice).
        while True:
            changed = False
            for k in range(self.r-2,int(self.R[meet])-1,-1):
                s,t = self.edges[k]
                src = s[c[t] & ~c[s]]
                if len(src) >= 2:
                    add = np.flatnonzero(np.bincount(src) >= 2)
                    if len(add):
                        c[add] = True
                        changed = True
            if c[self.ix[meet]]:
                return None
            if not changed:
                break
            for s,t in self.edges:
                c[t[c[s]]] = True
        s,t = self.all_edges
        mins = c.copy()
        mins[t[c[s]]] = False
        key = tuple(map(int,self.f[mins]))
        assert len(key) >= 2
        return key,c

    def extend(self,c):
        return Mat(np.concatenate((self.R,
            self.R + (~c[self.ix[self.cl]]).astype(np.int8))))

    def gamma(self):
        # Flag h counts via the EL-label in section 6.1. Theorem 4.9
        # keeps isolated ascents, excluding the last comparison.
        n,r = self.n,self.r
        d = (r-1)//2
        assert math.perm(n,r) < 2**63
        no = np.zeros((1,n+1,d+1),np.int64)
        yes = np.zeros_like(no)
        no[0,n,0] = 1
        for k,(s,t,j) in enumerate(self.local):
            pre = no.cumsum(axis=1)
            both = pre + yes.cumsum(axis=1)
            tag = t*(n+1)+j
            order = np.argsort(tag,kind="stable")
            tags = tag[order]
            starts = np.r_[0,np.flatnonzero(tags[1:] != tags[:-1])+1]
            dest = tags[starts]
            s,j = s[order],j[order]
            shape = (len(self.lev[k+1]),n+1,d+1)
            no = np.zeros(shape,np.int64)
            yes = np.zeros_like(no)
            no.reshape(-1,d+1)[dest] = np.add.reduceat(
                both[s,-1]-both[s,j],starts,axis=0)
            if 0 < k < r-1:
                asc = pre[s,np.maximum(j-1,0),:-1]
                asc[j==0] = 0
                yes.reshape(-1,d+1)[dest,1:] = np.add.reduceat(asc,starts,axis=0)
        return tuple(map(int,(no+yes).sum(axis=(0,1))))

    def iso_graph(self):
        cyclic = np.ones(len(self.f),bool)
        for i in range(self.n):
            cyclic &= self.R[self.f & ~(1<<i)] == self.fr
        cf = list(zip(map(int,self.f[cyclic]),map(int,self.fr[cyclic])))
        pts = Counter(tuple(j for j,(f,k) in enumerate(cf) if f>>i&1)
                      for i in range(self.n))
        graph = nx.Graph()
        for j,(f,k) in enumerate(cf):
            graph.add_node(j,c=("f",k,f.bit_count()))
        for i,(js,z) in enumerate(pts.items()):
            graph.add_node(-1-i,c=("p",z))
            graph.add_edges_from((-1-i,j) for j in js)
        return graph

def seed(s):
    return Mat([min(3,(u&15).bit_count())+min(3,((u>>4)&15).bit_count())
                +min(s,(u>>8).bit_count()) for u in range(1<<(s+9))])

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
    if s == 3:
        it = combinations_with_replacement(A,3)
    else:
        it = ((a,b,c) for (a,b),c in product(combinations_with_replacement(A,2),B))
    for ts in it:
        if all(a==b for name,a,b in ts):
            continue
        gen = tuple(sum(v[j]<<(4*i) for i,v in enumerate(ts)) for j in (1,2))
        yield gen,ts

tvar = sp.Symbol("t")
def cert(g):
    p = sp.Poly.from_list(g[::-1],tvar,domain=sp.QQ).sqf_part()
    seq = p.sturm()
    def var(ss):
        ss = [v for v in ss if v]
        return sum(a!=b for a,b in zip(ss,ss[1:]))
    v = (var([sp.sign(q.LC())*(-1)**q.degree() for q in seq]),
         var([sp.sign(q.eval(0)) for q in seq]),
         var([sp.sign(q.LC()) for q in seq]))
    return int(p.degree()),v

def cuts(r):
    return ([(-6,1),(-1,1),(-1,4),(-1,32),(0,1)] if r==9 else
            [(-2,1),(-1,1),(-1,8),(-1,32),(0,1)])

def margins(g,r):
    return tuple((-1)**i * sum(v*a**j*b**(4-j) for j,v in enumerate(g))
                 for i,(a,b) in enumerate(cuts(r)))

match = nx.algorithms.isomorphism.categorical_node_match("c",None)
def admit(m,path,pattern,table,rows):
    g = m.gamma()
    assert len(g)==5 and min(g)>0
    graph = m.iso_graph()
    # Different G implies nonisomorphism. For ties test the ranked
    # cyclic-flat/point incidence graph, a complete matroid invariant.
    if any(nx.is_isomorphic(graph,h,node_match=match) for h in table[g]):
        return False
    table[g].append(graph)
    d,v = cert(g)
    if v[0]-v[1] != d:
        print("EXACT FAILURE: seed s, rank, generators (bit masks), G, Sturm:",
              m.r-6,m.r,path,g,(d,v),flush=True)
        raise SystemExit
    roots = np.roots(g[::-1])
    gap = float(np.min(np.diff(np.sort(np.log(-roots.real))))) if np.all(np.isreal(roots)) else 0.
    rows.append(dict(path=path,pat=pattern,g=g,gap=gap,st=(d,v),
                     margin=margins(g,m.r),nf=len(m.f)))
    return True

def choosebeam(rows,width):
    order = sorted(rows,key=lambda a:(a["gap"],a["path"]))
    out,used,patterns,parents = [],set(),set(),Counter()
    for cap,unique in ((1,True),(2,True),(2,False),(width,False)):
        for a in order:
            p,pat = a["path"],a["pat"]
            if p in used or parents[p[:-1]] >= cap or (unique and pat in patterns):
                continue
            used.add(p); patterns.add(pat); parents[p[:-1]] += 1
            out.append(a)
            if len(out)==width:
                return out
    return out

def proposal(m,n0,rng):
    r,f,R,fr = m.r,m.f,m.R,m.fr
    old = ((1<<m.n)-1)^((1<<n0)-1)
    triple = rng.random() < .46
    mode = rng.randrange(5)
    k = (r-1 if mode in (0,1) else rng.randrange(2,r))
    pool = m.lev[k]
    if old.bit_count() >= 2 and rng.random() < .85:
        z = f[pool]&old
        sub = pool[(z!=0)&(z!=old)]
        if len(sub): pool = sub
    a = int(f[pool[rng.randrange(len(pool))]])
    def badpair(b):
        return fr + int(R[b]) > R[f&b] + R[f|b]
    ok = badpair(a)
    if mode == 0: ok &= fr == r-1
    elif mode == 1: ok &= fr >= r-3
    if rng.random() < .9:
        ok &= (f&old) != (a&old)
    ids = np.flatnonzero(ok)
    if not len(ids): return None
    b = int(f[ids[rng.randrange(len(ids))]])
    if not triple:
        return tuple(sorted((a,b)))
    ok = badpair(a) & badpair(b)
    if mode == 0: ok &= fr == r-1
    ids = np.flatnonzero(ok)
    if not len(ids): return None
    c = int(f[ids[rng.randrange(len(ids))]])
    return tuple(sorted((a,b,c)))

def replay(s,path):
    m = seed(s)
    for gen in path:
        m = m.extend(m.closecut(gen)[1])
    return m

def printstats(s,depth,rows,attempts):
    if not rows:
        print("EMPTY",s,depth,attempts,flush=True)
        return
    a = min(rows,key=lambda z:z["gap"])
    print("s/depth",s,depth,"proposals",attempts,"iso types",len(rows),
          "distinct G",len(set(z["g"] for z in rows)),
          "Sturm",dict(Counter(z["st"] for z in rows)),
          "min signed margins",tuple(min(z["margin"][i] for z in rows) for i in range(5)),
          "patterns",len(set(z["pat"] for z in rows)),
          "gap range",(round(a["gap"],8),round(max(z["gap"] for z in rows),8)),
          "smallest-gap anchor",a["path"],a["g"],a["nf"],flush=True)

for s in (3,4):
    m0 = seed(s)
    baseg = m0.gamma()
    print("SEED",s,baseg,cert(baseg),margins(baseg,m0.r),flush=True)
    table,rows = defaultdict(list),[]
    nfirst = 0
    for gen,ts in firstcuts(s):
        nfirst += 1
        key,c = m0.closecut(gen)
        expected = np.ones(len(m0.f),bool)
        for i,(_,a,b) in enumerate(ts):
            f = m0.f>>(4*i)
            expected &= ((f&a)==a)|((f&b)==b)
        assert np.array_equal(expected,c)
        admit(m0.extend(c),(gen,),tuple(z[0] for z in ts),table,rows)
    printstats(s,1,rows,nfirst)
    for depth in (2,3,4):
        beam = choosebeam(rows,10)
        parents = [replay(s,a["path"]) for a in beam]
        rngs = [random.Random(713091+10000*s+100*depth+i) for i in range(len(beam))]
        seen = [set() for _ in beam]
        accepted = [0]*len(beam)
        attempts = [0]*len(beam)
        table,rows = defaultdict(list),[]
        deadline = time.monotonic()+34
        for sweep in range(100):
            for i,(a,m,rng) in enumerate(zip(beam,parents,rngs)):
                if accepted[i]>=10 or time.monotonic()>=deadline:
                    continue
                attempts[i] += 1
                gen = proposal(m,m0.n,rng)
                if gen is None: continue
                ans = m.closecut(gen)
                if ans is None: continue
                key,c = ans
                if key in seen[i]: continue
                seen[i].add(key)
                prev = ((1<<m.n)-1)^((1<<m0.n)-1)
                pat = (len(gen),len(key),tuple(sorted(int(m.R[g]) for g in gen)),
                       tuple(sorted((g&prev).bit_count() for g in gen)))
                accepted[i] += admit(m.extend(c),a["path"]+(gen,),pat,table,rows)
            if all(x>=10 for x in accepted) or time.monotonic()>=deadline:
                break
        printstats(s,depth,rows,attempts)
        if not rows: break
```
