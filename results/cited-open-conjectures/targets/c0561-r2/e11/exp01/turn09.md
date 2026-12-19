```python
from math import comb
from collections import Counter
from time import monotonic

# Remaining size-109 branch: all triples shattered. First handle arbitrary
# central two-rank families, without fixing K or its witnesses. Complement
# to make m=|B_5| the minority. H is the set of omitted rank-four members.
R = int.bit_count
L = [a for a in range(512) if R(a)==4]
M = [a for a in range(512) if R(a)==5]
bit = {a:1<<i for i,a in enumerate(L)}
def footprint(xs):
    return sum(bit[a] for a in xs)
def subs(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1)&s
def positions(f):
    while f:
        b = f&-f
        yield b.bit_length()-1
        f ^= b
def kk(n,r,step):
    ans = 0
    for i in range(r,0,-1):
        if not n:
            break
        a = i
        while comb(a+1,i)<=n:
            a += 1
        n -= comb(a,i)
        ans += comb(a,i+step)
    return ans

shadows = [footprint(a for a in L if a&b==a) for b in M]
triples = [t for t in range(512) if R(t)==3]
stars = [footprint(a for a in L if a&t==t) for t in triples]
inc = [[i for i,t in enumerate(triples) if a&t==t] for a in L]
groups = [(s,[(footprint(a for a in L if a&s==t),t)
              for t in subs(s) if R(t) in (1,2)]) for s in L]

def params(m):
    h = 17+m
    b = 109-m
    F = h-kk(m,5,-1)
    E = kk(h,4,1)-m
    if min(F,E)<0:
        return None
    # In units of 42 the bonus must be >=103. Give every unanchored
    # probe one unit; give each extreme missing probe another, plus an
    # extra unit when singly anchored. Maximize over complementary pairs.
    base = max(h-m+p+F+E+min(F,m-p)+min(E,b-p) for p in range(m+1))
    need = max(11-F-E,(103-base+1)//2,0)
    return h,F,E,base,need

print("central-only minority sizes, with necessary interior-only probe counts:",
      [(m,params(m)[-1]) for m in range(4,55) if params(m)],flush=True)

def study(m,seconds):
    h,F,E,base,need = params(m)
    global3 = (4*h+4*kk(h,5,1))//5
    scale = 2520
    seen = set()
    counts = Counter()
    peak = -1
    first = None
    deadline = monotonic()+seconds

    def visit(H,active):
        nonlocal first,peak
        if H in seen:
            return
        if len(seen)%32==0 and monotonic()>deadline:
            raise TimeoutError
        seen.add(H)
        k = h-R(H)
        costs = sorted(R(f&~H) for f in shadows)
        dsum = sum(costs[:m])
        # Each pair of minority shadows intersects in at most one element.
        if (costs[m-1]>k or dsum-comb(m,2)>k or
            dsum*dsum>k*(dsum+m*(m-1))):
            counts["minority shadow"] += 1
            return
        residual = []
        free = 0
        rarecharges = [0]*126
        branch = {}
        for s,ms in active:
            ms = [(f,t) for f,t in ms if R(f&~H)<=k]
            if not ms:
                continue
            residual.append((s,ms))
            if any(not(f&~H) for f,t in ms):
                free += 1
            else:
                for f,t in ms:
                    g = f&~H
                    price = scale//R(g)
                    for i in positions(g):
                        rarecharges[i] += price
                    key = g if H else R(t)
                    branch.setdefault(key,g)
        if global3+len(residual)<need:
            counts["independent probes"] += 1
            peak = max(peak,global3+len(residual))
            return
        ds = [R(f&H) for f in stars]
        # With d holes in the six rank-four extensions of a triple, at
        # most max(0,d-4) distinct interior-only modes of trace size 3:
        # at d=6 any full witness must be a five-set containing the triple.
        zsum = sum(max(0,d-4) for d in ds)
        prices = [max([0]+[scale*(w-max(0,d-4))//(v-d)
                           for v,w in ((5,1),(6,2)) if d<v<=d+k]) for d in ds]
        charges = [0 if H&bit[a] else sum(prices[j] for j in js)
                   for a,js in zip(L,inc)]
        common = min(global3,sum(max(0,min(6,d+k)-4) for d in ds),
                     zsum+sum(sorted(charges,reverse=True)[:k])//scale)
        joint = zsum+free+sum(sorted((u+v for u,v in zip(charges,rarecharges)),
                                    reverse=True)[:k])//scale
        ub = min(joint,common+len(residual),
                 common+free+sum(sorted(rarecharges,reverse=True)[:k])//scale)
        if ub<need:
            peak = max(peak,ub)
            counts["charge bound"] += 1
            return
        if zsum+free>=need:
            counts["relaxation open"] += 1
            if first is None:
                first = ([a for a in L if H&bit[a]],k,zsum,free,ub)
            return
        if common+free>=need:
            # May also need to branch on additional size-three trace modes.
            # At the empty root all 5-of-6 footprints are conjugate.
            for f,d in zip(stars,ds):
                if d>=6 or d+k<5:
                    continue
                g = f&~H
                if d==5:
                    branch.setdefault(g if H else "star",g)
                else:
                    for i in positions(g):
                        v = g^(1<<i)
                        branch.setdefault(v if H else "star",v)
        minimal = []
        for v in sorted(set(branch.values()),key=lambda f:(R(f),f)):
            if not any((g&v)==g for g in minimal):
                minimal.append(v)
                visit(H|v,residual)

    try:
        visit(0,groups)
        status = "open" if first is not None else "closed"
    except TimeoutError:
        status = "timeout"
    print("m",m,"h,F,E,extreme-only units,need",params(m),
          "global size-three-mode UB",global3,"nodes",len(seen),
          "terminal counts",dict(counts),"peak pruned",peak,
          "status",status,"first open",first,flush=True)

for m in range(4,16):
    if params(m):
        study(m,21)
```
