```python
from collections import defaultdict, Counter
from functools import lru_cache
from fractions import Fraction
from math import comb, lcm

# Size 25. Strengthen the separated bonus bound of turn 14 recursively:
# compute a Pareto lower envelope for the numbers of shattered 2-,3-,4-
# probes, retaining the exact support size of each slice. All 9 points
# vary in the remaining case. A credit failure has a shattered four-set.
R = int.bit_count
def choose(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def shadow(n,r):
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

def budget(e,u,v):
    # Strengthen by the faces of the required shattered four-set in the
    # ambient family, even when testing a lower-dimensional slice.
    return 189*max(6,e)+144*max(4,u)+42*max(1,v)<4032

def pareto(xs):
    ans = []
    for e,u,v in sorted(set(xs)):
        if not any(j<=u and k<=v for _,j,k in ans):
            ans.append((e,u,v))
    return tuple(ans)

@lru_cache(None)
def ballot(r):
    ws = [Fraction(choose(r,i)-choose(r,i-1),choose(r,i))
          if i<=r//2 else Fraction(0) for i in range(5)]
    d = lcm(*(x.denominator for x in ws))
    return d,tuple(int(x*d) for x in ws)

base = defaultdict(set)
for r in range(6):
    pts = list(range(1<<r))
    inc = [sum(1<<a for a in pts if a&b not in (a,b)) for b in pts]
    probes = [s for s in pts if 2<=R(s)<=4]
    def visit(P,B):
        if B:
            var = 0
            for b in B:
                var |= b^B[0]
            if var==(1<<r)-1:
                h = Counter(R(s) for s in probes if
                            len({b&s for b in B})==1<<R(s))
                vec = (h[2],h[3],h[4])
                if budget(*vec):
                    base[r,len(B)].add(vec)
        while P:
            v = P&-P
            P ^= v
            a = v.bit_length()-1
            visit(P&inc[a],B+(a,))
    visit((1<<len(pts))-1,())
tab = {key:pareto(vs) for key,vs in base.items()}

@lru_cache(None)
def valid(r,n):
    out = []
    den,ws = ballot(r)
    for e in range(min(18,choose(r,2) if n>=4 else 0)+1):
        for u in range(min(19,choose(r,3) if n>=8 else 0)+1):
            if shadow(u,3)>e:
                break
            for v in range((choose(r,4) if n>=16 else 0)+1):
                if not budget(e,u,v) or shadow(v,4)>u:
                    break
                if 1+r+e+u+v<n:
                    continue
                if r<=8 and sum(x*y for x,y in zip((1,r,e,u,v),ws))<den*n:
                    continue
                out.append((e,u,v))
    return out

def dominates(actual,lower):
    e,u,v = actual
    return any(i<=e and j<=u and k<=v for i,j,k in lower)

# For fixed child supports x,y and their intersection d, a child lower
# vector is represented by that many witness probes of each rank. The
# chosen witnesses need not form a down-set. If i common rank-2 and j
# common rank-3 witnesses are used, they contribute i triples and j
# fours through the splitting point, in addition to the union off it.
def combine(x,y,d,A,C):
    ae,au,av = A
    ce,cu,cv = C
    for i in range(min(ae,ce,choose(d,2))+1):
        e = d+ae+ce-i
        if e>18:
            continue
        for j in range(min(au,cu,choose(d,3))+1):
            u,v = au+cu-j+i,av+cv-min(av,cv,choose(d,4))+j
            if budget(e,u,v):
                yield e,u,v

for r in (6,7,8,9):
    tally = 0
    for n in (range(2,25) if r<9 else [25]):
        if n>choose(r,r//2):
            continue
        vecs = valid(r,n)
        if not vecs:
            continue
        by_k = {}
        for k in range(1,n//2+1):
            raw = set()
            for x in range(r):
                for a in tab.get((x,n-k),()):
                    for y in range(x+1):
                        for c in tab.get((y,k),()):
                            raw.update(combine(x,y,y,a,c))
            env = pareto(raw)
            by_k[k] = [v for v in vecs if dominates(v,env)]
        passed = set(v for vs in by_k.values() for v in vs)
        # Additional bound from ALL variable splitting points. For a point
        # of shattered-pair degree d, allow any split (not necessarily a
        # minimum column). Count how many points could have each degree;
        # their degrees must sum to 2*h2. Non-minimum column classes can
        # be no smaller than the chosen minimum.
        if r>=7 and passed:
            new = {}
            envelopes = {}
            for k in range(1,n//2+1):
                for d in range(r):
                    raw = set()
                    for x in range(d,r):
                        for a in tab.get((x,n-k),()):
                            for y in range(d,r-x+d):
                                for c in tab.get((y,k),()):
                                    raw.update(combine(x,y,d,a,c))
                    envelopes[k,d] = pareto(raw)
            for k,vs in by_k.items():
                res = []
                for v in vs:
                    e,u,f = v
                    ds = [d for d in range(r) if any(dominates(v,envelopes[l,d])
                          for l in range(k,n//2+1))]
                    if not ds or not r*min(ds)<=2*e<=r*max(ds):
                        continue
                    # A shattered i-set needs i vertices of degree >=i-1.
                    clique = 4 if f else 3 if u else 2 if e else 1
                    hi = [d for d in ds if d>=clique-1]
                    if not hi or clique*min(hi)+(r-clique)*min(ds)>2*e:
                        continue
                    res.append(v)
                new[k] = res
            by_k = new
            passed = set(v for vs in by_k.values() for v in vs)
        tab[r,n] = pareto(passed)
        tally += len(tab[r,n])
        if r==9:
            for k,vs in by_k.items():
                possible = [v for v in vs if v[2]>=1]
                print("size 25, minimum column minority",k,
                      "remaining exact count triples (h2,h3,h4)",len(possible),
                      "Pareto minima",pareto(possible),flush=True)
    print("active dimension",r,"retained slice lower-envelope points",tally,flush=True)
```
