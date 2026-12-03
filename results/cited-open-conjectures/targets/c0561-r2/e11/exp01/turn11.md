```python
from math import comb, lcm
from functools import lru_cache
from collections import Counter
from time import monotonic
import networkx as nx

# Size 109, all triples shattered, ranks 4 and 5 only. Classify the
# minority five-families of support exactly 8 by splitting at a point of
# minimum positive degree. The other seven points need no symmetry in B.
N, pivot, R = 511, 128, int.bit_count
L = [a for a in range(512) if R(a)==4]
F = [a for a in range(512) if R(a)==5]
lb = {a:1<<i for i,a in enumerate(L)}
fb = {a:1<<i for i,a in enumerate(F)}
links = [a for a in L if a<128]
ln = len(links)
atoms = [(1<<i) for i in range(ln)]
link_at = [sum(v for v,a in zip(atoms,links) if a>>j&1) for j in range(7)]
sh = {a:sum(lb[z] for z in L if z&a==z) for a in F}
link_sh = [sh[pivot|a] for a in links]
on = sum(lb[a] for a in L if a&pivot)
scale = lcm(*range(1,17))

def indices(x):
    while x:
        b = x&-x
        yield b.bit_length()-1
        x ^= b

def subs(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1)&s

@lru_cache(None)
def kk(n,r):
    z = 0
    for i in range(r,0,-1):
        if not n:
            break
        a = i
        while comb(a+1,i)<=n:
            a += 1
        n -= comb(a,i)
        z += comb(a,i-1)
    return z

rows = []
for s in L:
    row = [(sum(lb[a] for a in L if a&s==t),sum(fb[a] for a in F if a&s==t),84)
           for t in subs(s)]
    rows.append(row+[(lb[s],fb[N^s],42)])

atlas = {}
for g in nx.graph_atlas_g():
    if len(g)!=7:
        continue
    base = tuple(127^((1<<i)|(1<<j)) for i,j in g.edges())
    H = 0
    for a in base:
        H |= sh[a]
    atlas.setdefault(len(base),[]).append((base,H,tuple(sum(a>>j&1 for a in base)
                                                       for j in range(7))))

def run(m, seconds):
    h = 17+m
    stat = Counter()
    types = Counter()
    peak = [-1,-1]
    deadline = monotonic()+seconds
    candidate = []
    def tick():
        stat["enumeration nodes"] += 1
        if stat["enumeration nodes"]%128==1 and monotonic()>deadline:
            raise TimeoutError

    def examine(base,chosen,H):
        M = base+tuple(pivot|links[i] for i in indices(chosen))
        assert len(M)==m and R(H)<=h
        stat["placements"] += 1
        types[h-R(H)] += 1
        mm = sum(fb[a] for a in M)
        k0 = h-R(H)
        # Discard permanently impossible modes. Any remaining conflicts
        # are exclusively with optional members of the dominant rank.
        rr = [[(f&~H,w) for f,g,w in row if not mm&g and R(f&~H)<=k0]
              for row in rows]
        seen = set()
        def dual(X):
            if X in seen or candidate:
                return
            seen.add(X)
            stat["bonus nodes"] += 1
            if stat["bonus nodes"]%128==1 and monotonic()>deadline:
                raise TimeoutError
            k = k0-R(X)
            baseval = ind = miss = pmiss = 0
            prices,mp = [0]*126,[0]*126
            branches = set()
            for row in rr:
                opts = [(f&~X,w) for f,w in row if R(f&~X)<=k]
                z = max((w for f,w in opts if not f),default=0)
                baseval += z
                ind += max((w for f,w in opts),default=0)
                miss += z==84
                pmiss += any(w==84 for f,w in opts)
                loc,mloc = {},{}
                for f,w in opts:
                    if w<=z:
                        continue
                    size = R(f)
                    assert scale%size==0
                    a = scale*(w-z)//size
                    branches.add(f)
                    for i in indices(f):
                        loc[i] = max(loc.get(i,0),a)
                        if w==84:
                            mloc[i] = max(mloc.get(i,0),scale//size)
                for i,v in loc.items():
                    prices[i] += v
                for i,v in mloc.items():
                    mp[i] += v
            ub = min(ind,baseval+sum(sorted(prices,reverse=True)[:k])//scale)
            mu = min(pmiss,miss+sum(sorted(mp,reverse=True)[:k])//scale)
            if mu<11 or ub<=4284:
                stat["missing cut" if mu<11 else "bonus cut"] += 1
                if mu>=11:
                    peak[0] = max(peak[0],ub)
                peak[1] = max(peak[1],mu)
                return
            if baseval>4284 and miss>=11:
                holes = H|X
                for i in range(126):
                    if R(holes)==h:
                        break
                    holes |= 1<<i
                B = set(M)|{a for a in L if not lb[a]&holes}
                assert len(B)==109 and all(a==b or (a&b)!=a for a in B for b in B)
                hh = [sum(len({a&s for a in B})==1<<j for s in range(512)
                          if R(s)==j) for j in range(5)]
                t4 = sum(s not in B and N^s not in B and len({a&s for a in B})==16
                         for s in L)
                D252 = sum(w*v for w,v in zip((252,224,189,144,84),hh))-252*109
                assert 42*t4>D252 and 126-hh[4]>=11
                candidate.append((sorted(B),hh,t4,D252,31752+42*t4-D252))
                return
            mins = []
            for f in sorted(branches,key=lambda f:(R(f),f)):
                if not any((g&f)==g for g in mins):
                    mins.append(f)
                    dual(X|f)
        dual(0)

    def complete(base,d,chosen,P,H,degs):
        tick()
        rem = d-R(chosen)
        if candidate or R(P)<rem:
            return
        for j,v in enumerate(degs):
            gap = d-v
            if gap>rem or gap>R(P&link_at[j]):
                return
            if gap==rem and rem:
                P &= link_at[j]
        if R(P)<rem:
            return
        if not rem:
            examine(base,chosen,H)
            return
        # The d links have at least KK(d,4) lower-shadow triples on the
        # pivot. Each link not already in the off-pivot shadow costs one
        # more off-pivot hole and these holes are all distinct.
        off = R(H&~on)
        allowed_off = h-off-max(R(H&on),kk(d,4))
        if allowed_off<0:
            return
        inside = sum(atoms[i] for i in indices(P) if H&lb[links[i]])
        if rem-R(inside)>allowed_off:
            return
        if allowed_off==0:
            P = inside
        costs = []
        usable = 0
        for i in indices(P):
            c = R(link_sh[i]&~H)
            if R(H)+c<=h:
                usable |= atoms[i]
                costs.append(c)
        if len(costs)<rem:
            return
        # Distinct links have at most one common lower-shadow member.
        D = sum(sorted(costs)[:rem])
        k = h-R(H)
        if D-comb(rem,2)>k or D*D>k*(D+rem*(rem-1)):
            return
        while R(usable)>=rem:
            u = usable&-usable
            usable ^= u
            i = u.bit_length()-1
            a = links[i]
            complete(base,d,chosen|u,usable,H|link_sh[i],
                     tuple(v+((a>>j)&1) for j,v in enumerate(degs)))

    try:
        for d in range(1,5*m//8+1):
            if max(d,kk(m-d,5))+kk(d,4)>h:
                continue
            for base,H,degs in atlas.get(m-d,()):
                if max(d,R(H))+kk(d,4)<=h:
                    complete(base,d,0,(1<<ln)-1,H,degs)
                if candidate:
                    break
            if candidate:
                break
        status = "credit failure" if candidate else "excluded"
    except TimeoutError:
        status = "unfinished"
    print("support 8, m",m,"status",status,"counts",dict(stat),
          "feasible placements by residual holes",dict(types),
          "peak pruned [bonus if missing cut passes,missing count]",peak,flush=True)
    if candidate:
        print("masks,h,t4,252D9,score",candidate[0],flush=True)

for m in (22,16,15,14,13,12,11,10,9,8,7):
    run(m,24)
```
