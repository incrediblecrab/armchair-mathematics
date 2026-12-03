```python
from math import comb
from functools import lru_cache
from collections import Counter
import networkx as nx

R = int.bit_count
L = [a for a in range(512) if R(a)==4]
five = [a for a in range(512) if R(a)==5]
bit = {a:1<<i for i,a in enumerate(L)}
q,cut = 109,4284

def sub(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1)&s

def indices(z):
    while z:
        v = z&-z
        yield v.bit_length()-1
        z ^= v

@lru_cache(None)
def shadow(n,r):
    x = 0
    for i in range(r,0,-1):
        if not n:
            break
        a = i
        while comb(a+1,i)<=n:
            a += 1
        x += comb(a,i-1)
        n -= comb(a,i)
    return x

def degrees(m,v):
    # At an active coordinate of degree d, the shadow off that point
    # contains both the d links and the shadow of the m-d nonincident sets.
    # The shadow on the point has at least shadow(d,4) members.
    return [d for d in range(1,m+1) if d<=comb(v-1,4) and m-d<=comb(v-1,5)
            and max(d,shadow(m-d,5))+shadow(d,4)<=17+m]

def support_ok(m,v):
    ds = degrees(m,v)
    sums = {0}
    for _ in range(v):
        sums = {s+d for s in sums for d in ds if s+d<=5*m}
    return 5*m in sums

ms = list(range(7,23))+[52,53,54]
print("minority rank-five size -> possible support sizes by degree/shadow test:",
      {m:[v for v in range(5,10) if support_ok(m,v)] for m in ms},flush=True)

# Balanced case: all minority sets on eight points; at most one rank-four
# member on those points because at most four five-sets there are absent,
# and each exceptional four-set requires its own distinct four-set shadow
# of forbidden five-sets. Thus at most four deletions from this container.
C = [a for a in five if not a&256]+[a for a in L if a&256]
cb = {a:1<<i for i,a in enumerate(C)}
modes = {s:{sum(cb[a] for a in C if a&s==t) for t in sub(s)} for s in L}
sizes = Counter(R(f) for fs in modes.values() for f in fs if R(f)<=4)
small = {f for fs in modes.values() for f in fs if R(f)==4}
single = Counter(f for fs in modes.values() for f in fs if R(f)==1)
assert set(sizes)<= {1,4}
ub = max(4*max(single.values()),max(sum(any(f&H==f for f in fs)
           for fs in modes.values()) for H in small))
print("balanced container size",len(C),"footprint histogram through cost four",
      dict(sizes),"max cost-one multiplicity",max(single.values()),
      "missing-four UB after <=4 deletions",ub,"needed 11",flush=True)
assert all(not support_ok(m,9) for m in (52,53,54)) and ub<11

# For support <=7 the minority is exactly the complements, within [7],
# of the edges of a seven-vertex graph. The atlas exhausts its isomorphism
# types, with no symmetry restriction on subsequent rank-four selections.
fb = {a:1<<i for i,a in enumerate(five)}
probe_modes = []
for s in L:
    row = [(sum(bit[a] for a in L if a&s==t),
            sum(fb[a] for a in five if a&s==t),84) for t in sub(s)]
    row.append((bit[s],fb[511^s],42))
    probe_modes.append(row)
lower = {a:sum(bit[z] for z in L if z&a==z) for a in five}
atlas = [g for g in nx.graph_atlas_g() if len(g)==7]
stats = {m:Counter() for m in range(7,22)}
peak = Counter()
witness = []

def study(M,st,m):
    h = 17+m
    H0 = 0
    for a in M:
        H0 |= lower[a]
    if R(H0)>h:
        st["shadow"] += 1
        return
    st["feasible minority"] += 1
    MM = sum(fb[a] for a in M)
    rows = [[(f,w) for f,g,w in row if not MM&g and R(f&~H0)<=h-R(H0)]
            for row in probe_modes]
    seen = set()
    def visit(H):
        if H in seen:
            return
        seen.add(H)
        st["nodes"] += 1
        k = h-R(H)
        base = ind = free4 = poss4 = 0
        prices = [0]*126
        mp = [0]*126
        branch = set()
        for row in rows:
            rr = [(f&~H,w) for f,w in row if R(f&~H)<=k]
            z = max((w for f,w in rr if not f),default=0)
            base += z
            ind += max((w for f,w in rr),default=0)
            free4 += z==84
            poss4 += any(w==84 for f,w in rr)
            local,miss = {},{}
            for f,w in rr:
                if w<=z:
                    continue
                branch.add(f)
                assert 2520%R(f)==0
                a = 2520*(w-z)//R(f)
                for i in indices(f):
                    local[i] = max(local.get(i,0),a)
                    if w==84:
                        miss[i] = max(miss.get(i,0),2520//R(f))
            for i,v in local.items():
                prices[i] += v
            for i,v in miss.items():
                mp[i] += v
        upper = min(ind,base+sum(sorted(prices,reverse=True)[:k])//2520)
        missUB = min(poss4,free4+sum(sorted(mp,reverse=True)[:k])//2520)
        if upper<=cut or missUB<11:
            st["pruned"] += 1
            if missUB>=11:
                peak[m] = max(peak[m],upper)
            return
        if base>cut and free4>=11:
            holes = H
            for i in range(126):
                if R(holes)==h:
                    break
                holes |= 1<<i
            B = set(M)|{a for a in L if not bit[a]&holes}
            assert len(B)==109
            hh = [sum(len({a&s for a in B})==1<<j for s in range(512)
                      if R(s)==j) for j in range(5)]
            t4 = sum(s not in B and (511^s) not in B and
                     len({a&s for a in B})==16 for s in L)
            D252 = sum(w*x for w,x in zip((252,224,189,144,84),hh))-252*109
            assert 42*t4>D252
            witness.append((sorted(B),hh,t4,D252))
            return
        mins = []
        for f in sorted(branch,key=lambda f:(R(f),f)):
            if not any(f&v==v for v in mins):
                mins.append(f)
                visit(H|f)
                if witness:
                    return
    visit(H0)

for g in atlas:
    m = g.number_of_edges()
    if m not in stats:
        continue
    M = [127^((1<<i)|(1<<j)) for i,j in g.edges()]
    study(M,stats[m],m)
    if witness:
        print("CREDIT FAILURE: masks,h,t4,252D9",witness,flush=True)
        break
for m,st in stats.items():
    print("support<=7, m",m,dict(st),"largest pruned bonus UB with cut",
          peak.get(m),flush=True)
```
