```python
from math import comb, lcm
from functools import lru_cache
from collections import Counter
from time import monotonic
import networkx as nx

# Remaining support-nine minority families at size 109. Peel a minimum-degree
# point twice: first in the five-family on nine points, then in its deletion
# on eight points (where the second degree may be zero). The seven-point
# deletion is represented exactly by complements of edges in the graph atlas.
R, N, q = int.bit_count, 511, 109
L = [a for a in range(512) if R(a)==4]
F = [a for a in range(512) if R(a)==5]
lb = {a:1<<i for i,a in enumerate(L)}
fb = {a:1<<i for i,a in enumerate(F)}
sh = {a:sum(lb[z] for z in L if z&a==z) for a in F}

def subs(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1)&s

def indices(f):
    while f:
        b = f&-f
        yield b.bit_length()-1
        f ^= b

@lru_cache(None)
def kk(n,r):
    if n>comb(9,r):
        return 1000
    z = 0
    for i in range(r,0,-1):
        if not n:
            break
        a = i
        while comb(a+1,i)<=n:
            a += 1
        z += comb(a,i-1)
        n -= comb(a,i)
    return z

atlas = {}
for g in nx.graph_atlas_g():
    if len(g)==7:
        M = tuple(127 ^ (1<<i) ^ (1<<j) for i,j in g.edges())
        H = 0
        for a in M:
            H |= sh[a]
        atlas.setdefault(len(M),[]).append((M,H))

rows = []
for s in L:
    row = [(sum(lb[a] for a in L if a&s==t),sum(fb[a] for a in F if a&s==t),84)
           for t in subs(s)]
    rows.append(row+[(lb[s],fb[N^s],42)])

tables = {}
for j in (7,8):
    pivot = 1<<j
    links = [a for a in L if a<pivot]
    tables[j] = (links,[sh[pivot|a] for a in links],
                 [sum(1<<i for i,a in enumerate(links) if a>>v&1) for v in range(j)],
                 sum(lb[a] for a in L if a&pivot))

def run(m,seconds=32):
    h = 17+m
    stat, holes_hist = Counter(),Counter()
    deadline = monotonic()+seconds
    peak = [-1,-1]
    candidate = []
    def tick(name):
        stat[name] += 1
        if stat[name]%128==1 and monotonic()>deadline:
            raise TimeoutError

    def examine(M,H):
        tick("placements")
        assert len(M)==m and R(H)<=h
        union = 0
        for a in M:
            union |= a
        assert union==N
        k0 = h-R(H)
        holes_hist[k0] += 1
        scale = lcm(*range(1,k0+1)) if k0 else 1
        selected = sum(fb[a] for a in M)
        rr = [[(f&~H,w) for f,g,w in row if not selected&g and R(f&~H)<=k0]
              for row in rows]
        seen = set()
        def visit(X):
            if X in seen or candidate:
                return
            seen.add(X)
            tick("bonus nodes")
            k = k0-R(X)
            base = ind = miss = possible = 0
            prices,mp = [0]*126,[0]*126
            branch = set()
            for row in rr:
                opts = [(f&~X,w) for f,w in row if R(f&~X)<=k]
                z = max((w for f,w in opts if not f),default=0)
                base += z
                ind += max((w for f,w in opts),default=0)
                miss += z==84
                possible += any(w==84 for f,w in opts)
                loc,mloc = {},{}
                for f,w in opts:
                    if w<=z:
                        continue
                    branch.add(f)
                    price = (w-z)*(scale//R(f))
                    for i in indices(f):
                        loc[i] = max(loc.get(i,0),price)
                        if w==84:
                            mloc[i] = max(mloc.get(i,0),scale//R(f))
                for i,p in loc.items():
                    prices[i] += p
                for i,p in mloc.items():
                    mp[i] += p
            upper = min(ind,base+sum(sorted(prices,reverse=True)[:k])//scale)
            mu = min(possible,miss+sum(sorted(mp,reverse=True)[:k])//scale)
            if mu<11 or upper<=4284:
                stat["missing cut" if mu<11 else "bonus cut"] += 1
                peak[1] = max(peak[1],mu)
                if mu>=11:
                    peak[0] = max(peak[0],upper)
                return
            if base>4284 and miss>=11:
                holes = H|X
                for i in range(126):
                    if R(holes)==h:
                        break
                    holes |= 1<<i
                B = set(M)|{a for a in L if not lb[a]&holes}
                assert len(B)==q and all(a==b or (a&b)!=a for a in B for b in B)
                hh = [sum(len({a&s for a in B})==1<<j for s in range(512) if R(s)==j)
                      for j in range(5)]
                t4 = sum(len({a&s for a in B})==16 and s not in B and N^s not in B
                         for s in L)
                D252 = sum(w*v for w,v in zip((252,224,189,144,84),hh))-252*q
                assert 42*t4>D252 and 126-hh[4]>=11
                candidate.append((sorted(B),hh,t4,D252,31752+42*t4-D252))
                return
            mins = []
            for f in sorted(branch,key=lambda f:(R(f),f)):
                if not any((g&f)==g for g in mins):
                    mins.append(f)
                    visit(X|f)
        visit(0)

    def extend(j,d,M,H,cap,done):
        # Adjoin d sets through point 2^j. All j older points need
        # final degree >=d, so the designated pivot is a minimum.
        links,ss,at,on = tables[j]
        deg0 = tuple(sum(a>>u&1 for a in M) for u in range(j))
        def rec(P,ch,H,degs):
            tick("peel "+str(j+1))
            if candidate:
                return
            rem = d-R(ch)
            if R(P)<rem:
                return
            for u,v in enumerate(degs):
                gap = d-v
                if gap>rem or gap>R(P&at[u]):
                    return
                if rem and gap==rem:
                    P &= at[u]
            if R(P)<rem:
                return
            if not rem:
                done(M+tuple((1<<j)|links[i] for i in indices(ch)),H)
                return
            slack = cap-R(H&~on)-max(R(H&on),kk(d,4))
            if slack<0:
                return
            inside = sum(1<<i for i in indices(P) if H&lb[links[i]])
            if rem-R(inside)>slack:
                return
            if not slack:
                P = inside
            use = 0
            costs = []
            k = cap-R(H)
            for i in indices(P):
                cost = R(ss[i]&~H)
                if cost<=k:
                    use |= 1<<i
                    costs.append(cost)
            if len(costs)<rem:
                return
            cost = sum(sorted(costs)[:rem])
            if cost-comb(rem,2)>k or cost*cost>k*(cost+rem*(rem-1)):
                return
            while R(use)>=rem:
                b = use&-use
                use ^= b
                i = b.bit_length()-1
                rec(use,ch|b,H|ss[i],tuple(v+((links[i]>>u)&1)
                                            for u,v in enumerate(degs)))
        rec((1<<len(links))-1,0,H,deg0)

    try:
        for d in range(1,5*m//9+1):
            n = m-d
            cap = h-kk(d,4)
            if max(d,kk(n,5))>cap:
                continue
            def got_eight(M,H):
                tick("eight-point bases")
                extend(8,d,M,H,h,examine)
            for e in range(5*n//8+1):
                if max(e,kk(n-e,5))+kk(e,4)>cap:
                    continue
                for M,H in atlas.get(n-e,()):
                    if max(e,R(H))+kk(e,4)<=cap:
                        extend(7,e,M,H,cap,got_eight)
                    if candidate:
                        break
        status = "credit failure" if candidate else "excluded"
    except TimeoutError:
        status = "unfinished"
    print("support 9, m",m,status,"counts",dict(stat),"placements by spare holes",
          dict(holes_hist),"peak pruned [bonus if missing cut passes,missing count]",peak,
          flush=True)
    if candidate:
        print("masks,h,t4,252D9,score:",candidate[0],flush=True)

for m in (22,13,12,11,10,9,8,7):
    run(m)

# Catalogue the remaining rank profiles for mode branching. At rank four,
# holes above selected triples are disjoint from holes below rank 5/6
# members, since an intersection would compare two selected members.
# Apply the same disjoint-shadow bound after complementing.
def fit(p):
    a,b,c,d = p
    return b+kk(a,6)+kk(c+kk(d,6),5)<=126
pairs = {}
for a in range(35):
    for d in range(35-a):
        if not a+d:
            continue
        for b in range(106):
            c = q-a-b-d
            if not 0<=c<=b or (c==b and a>d):
                continue
            p = (a,b,c,d)
            if fit(p) and fit(p[::-1]):
                pairs.setdefault((a,d),[]).append((b,c))
print("offcentral profiles after disjoint-shadow cuts, normalized b4>=b5;",
      "(b3,b6) -> possible b5:",{key:[c for b,c in val] for key,val in pairs.items()},
      flush=True)
```
