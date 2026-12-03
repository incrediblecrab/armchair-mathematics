```python
from itertools import combinations, product
from functools import lru_cache, reduce
from operator import or_
from collections import defaultdict, Counter
from math import factorial
from time import monotonic
import networkx as nx

start = monotonic()

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def U(xs):
    return reduce(or_, xs, 0)

def grid(a,b):
    return sum(b << (5*i) for i in bits(a))

# Generate the ordered cuts directly on ten vertices.
cuts = []
loc = set()
nc = 0
for a,b in combinations(range(10),2):
    rem = 1023 ^ (1<<a) ^ (1<<b)
    p = (rem-1)&rem
    while p:
        q = rem^p
        nc += 1
        if min(p.bit_count(),q.bit_count()) >= 2:
            x,y = grid(p&31,q&31),grid(q>>5,p>>5)
            loc.update((x,y))
            cuts.append((x,y,grid(p&31,q>>5),grid(q&31,p>>5)))
        p = (p-1)&rem
assert nc == 11430
loc = sorted(loc)
li = {m:i for i,m in enumerate(loc)}
cuts = [(li[x],li[y],f,h) for x,y,f,h in cuts]

# Generate every F by extending a matching triple, deduplicating extensions.
fs = set()
for t in combinations(range(25),3):
    if len({e//5 for e in t}) == len({e%5 for e in t}) == 3:
        for e in set(range(25))-set(t):
            fs.add(tuple(sorted((*t,e))))
assert len(fs)==7800
def sig(f):
    return (tuple(sum(e//5==i for e in f) for i in range(5)),
            tuple(sum(e%5==j for e in f) for j in range(5)))

# Independent enumeration by columns, with each column's sum fixed by H.
# Rows point out of X, and into Y (so the Y matrix is transposed).
@lru_cache(maxsize=64)
def bycols(hd):
    opts = [[sum(1<<(5*i+j) for i in t)
             for t in combinations([i for i in range(5) if i!=j],4-d)]
            for j,d in enumerate(hd)]
    out = defaultdict(list)
    for a,b,c,d,e in product(*opts):
        z = a|b|c|d|e
        s = tuple(3-((z>>(5*i))&31).bit_count() for i in range(5))
        if min(s)>=0:
            out[s].append(z)
    return out

@lru_cache(maxsize=512)
def profiles(hd,fd):
    mm = bycols(hd).get(fd,[])
    yes = [0]*25
    for i,m in enumerate(mm):
        for e in bits(m):
            yes[e] |= 1<<i
    allm = (1<<len(mm))-1
    return mm, [allm ^ U(yes[e] for e in bits(z)) for z in loc]

def solve(hr):
    h = sum(1<<(5*x+y) for y,r in enumerate(hr) for x in bits(r))
    he = list(bits(h))
    hd,kd = sig(he)
    g = nx.Graph()
    g.add_nodes_from(range(10))
    g.add_edges_from((e//5,5+e%5) for e in he)
    autos = []
    swap = False
    for m in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter():
        if m[0]>=5:
            swap = True
        else:
            autos.append([5*m[e//5]+m[5+e%5]-5 for e in range(25)])
    nh = (1 if swap else 2)*factorial(5)**2//len(autos)
    groups = defaultdict(list)
    todo = fs.copy()
    while todo:
        f = min(todo) if len(todo)==len(fs) else next(iter(todo))
        orb = {tuple(sorted(t[e] for e in f)) for t in autos}
        assert orb <= todo
        todo -= orb
        groups[sig(f)].append((f,len(orb)))

    xx,yy = [],[]
    cx,cy = [0]*len(loc),[0]*len(loc)
    fe,classes = [0]*25,[0]*10
    for x,y,f,hcross in cuts:
        z = h&hcross
        if z&(z-1):
            continue
        bit = 1<<len(xx)
        xx.append(x); yy.append(y)
        cx[x] |= bit; cy[y] |= bit
        classes[1+he.index(z.bit_length()-1) if z else 0] |= bit
        for e in bits(f):
            fe[e] |= bit

    @lru_cache(None)
    def side(s,right):
        rr,blank = profiles(kd if right else hd,s)
        possible = U(c for c,b in zip(cy if right else cx,blank) if b)
        return rr,blank,possible

    hist = Counter()
    best = -1
    for (fd,gd),ff in groups.items():
        xr,xb,xc = side(fd,False)
        yr,yb,yc = side(gd,True)
        n,m = len(xr),len(yr)
        if not n*m:
            continue
        allp = (1<<(n*m))-1
        stripe = (1<<m)-1
        spread = allp//stripe
        possible = xc&yc
        xrep,yrep,rect = {(1<<n)-1:allp},{stripe:allp},{}
        def cover(c):
            acc = 0
            for i in bits(c):
                if i not in rect:
                    a,b = xb[xx[i]],yb[yy[i]]
                    if a not in xrep:
                        xrep[a] = sum(stripe<<(m*j) for j in bits(a))
                    if b not in yrep:
                        yrep[b] = b*spread
                    rect[i] = xrep[a]&yrep[b]
                acc |= rect[i]
                if acc==allp:
                    break
            return acc
        rank = 4 if max(fd)==max(gd)==1 else 3
        for (a,b,c,d),wt in ff:
            usable = possible & ~(fe[a]|fe[b]|fe[c]|fe[d])
            failed = cover(usable&classes[0])
            hist[rank,-1] += wt*failed.bit_count()
            strong = allp^failed
            if not strong:
                continue
            # Disjoint bins: move each completion that witnesses this arc up one bin.
            exact = [strong]
            for cls in classes[1:]:
                v = usable&cls
                if not v:
                    continue
                witness = strong&cover(v)
                if not witness:
                    continue
                new = [0]*(len(exact)+1)
                for j,t in enumerate(exact):
                    hit = t&witness
                    new[j] |= t^hit
                    new[j+1] |= hit
                if not new[-1]:
                    new.pop()
                exact = new
            best = max(best,len(exact)-1)
            for j,t in enumerate(exact):
                hist[rank,j] += wt*t.bit_count()
    return nh,best,hist

path = (3,6,12,24,16)
other = []
for g in nx.nonisomorphic_trees(10):
    c = nx.bipartite.color(g)
    x,y = ([i for i in sorted(g) if c[i]==s] for s in (0,1))
    if len(x)==5 and 3<=max(dict(g.degree()).values())<=4:
        other.append((nx.diameter(g),tuple(sum(1<<x.index(i) for i in g[j]) for j in y)))
shapes = [path]+[h for _,h in sorted(other,reverse=True)]
assert len(shapes)==32
tot = Counter()
treecount = 0
for i,h in enumerate(shapes):
    nh,best,dist = solve(h)
    treecount += nh
    for key,count in dist.items():
        tot[key] += nh*count
    print(i,h,"labeled_H",nh,"max",best,
          "fixed-H histogram (matching rank, -1=not strong or #private)",sorted(dist.items()),
          "sec",round(monotonic()-start,1),flush=True)
    if monotonic()-start>260 and i<31:
        print("partial, stopped after",i,flush=True)
        break
else:
    # Bipartite Prüfer codes: on either side omit the five constant length-4 codes.
    assert treecount==(5**4-5)**2
    print("ALL labeled on fixed X,Y:",treecount,"trees;",sorted(tot.items()),flush=True)

# Direct certificate for the path maximizer, independent of matrix/cut masks.
r = (50,81,137,517,14,323,294,780,664,240)
deletions = [sum(1<<i for i in t) for j in range(3) for t in combinations(range(10),j)]
def reach(rows,s,u):
    p = 1<<u
    while True:
        t = p | (U(rows[i] for i in bits(p)) & ~s)
        if t==p:
            return p
        p=t
assert all(reach(r,s,u)==1023^s for s in deletions for u in bits(1023^s))
cert = {}
for u,row in enumerate(r):
    for v in bits(row):
        rr = list(r); rr[u] ^= 1<<v
        for s in deletions:
            if s & ((1<<u)|(1<<v)):
                continue
            p = reach(rr,s,u)
            if not p>>v&1:
                q = 1023^(s|p)
                assert [(a,b) for a in bits(p) for b in bits(r[a]&q)]==[(u,v)]
                cert[u,v] = tuple(bits(p)),tuple(bits(s)),tuple(bits(q))
                break
print("path direct check:",len(deletions),"deletions;",len(cert),"critical of",
      sum(v.bit_count() for v in r),"; heavy witnesses",
      {e:w for e,w in cert.items() if e[0]>=5>e[1]})
```
