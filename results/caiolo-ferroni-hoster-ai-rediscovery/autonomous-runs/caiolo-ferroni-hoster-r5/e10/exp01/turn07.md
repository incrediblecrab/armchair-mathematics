```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb

# Exhaust every binary rank-5 matroid up to simplification. Generate
# subsets of PG(4,2) up to GL(5,2); use complementation after size 15.
# A color fingerprint is ONLY a filter. Every merge requires an actual
# invertible linear map checked on all 31 points.
r = 5
pts = tuple(range(1,32))
full = (1<<32)-2
def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m -= t

hyp = [sum(1<<p for p in pts if not ((p&f).bit_count()%2)) for f in range(32)]

def profile(E):
    H = defaultdict(int)
    for f in pts:
        H[(E&hyp[f]).bit_count()] |= 1<<f
    blocks = [v for k,v in sorted(H.items())]
    colors = [(int(bool(E&(1<<p))),tuple((b&hyp[p]).bit_count() for b in blocks))
              for p in range(32)]
    ct = Counter(colors[1:])
    key = (tuple((k,v.bit_count()) for k,v in sorted(H.items())),tuple(sorted(ct.items())))
    num = {c:k for k,c in enumerate(sorted(set(colors)))}
    col = tuple(num[c] for c in colors)
    buckets = defaultdict(list)
    for p in pts:
        buckets[col[p]].append(p)
    # Choose the least ambiguous basis in the source.
    source = [0]
    steps = []
    for _ in range(5):
        used = set(source)
        p = min((p for p in pts if p not in used),key=lambda p:(len(buckets[col[p]]),p))
        cos = [p^x for x in source]
        steps.append((col[p],tuple(col[x] for x in cos)))
        source += cos
    return key,(col,buckets,steps)

def isomorphic(src,dst):
    c,buckets,_ = dst
    def dfs(k,span):
        if k==5:
            return True
        color,vals = src[2][k]
        for x in buckets[color]:
            if x not in span and all(c[x^s]==v for s,v in zip(span,vals)):
                if dfs(k+1,span+[x^s for s in span]):
                    return True
        return False
    return dfs(0,[0])

# Precompute the actual binary subspace lattice. For a retained set E,
# a subspace W indexes a flat precisely when E hits W\H for every
# vector hyperplane H of W. Zero isn't stored in the masks.
levels = [{0}]
for k in range(5):
    nxt = set()
    for w in levels[-1]:
        el = (0,)+tuple(bits(w))
        rem = full & ~w
        while rem:
            p = (rem & -rem).bit_length()-1
            u = w | sum(1<<(p^a) for a in el)
            nxt.add(u)
            rem &= ~u
    levels.append(nxt)
flat = [(k,w) for k,lev in enumerate(levels) for w in sorted(lev)]
ranks = [k for k,w in flat]
sub = [[i for i,(l,v) in enumerate(flat[:j]) if l<k and w&v==v]
       for j,(k,w) in enumerate(flat)]
co = [[w^flat[i][1] for i in sub[j] if ranks[i]==k-1] for j,(k,w) in enumerate(flat)]
sup = [[] for _ in flat]
for j,L in enumerate(sub):
    for i in L:
        sup[i].append(j)
ts = [()]+[(i,) for i in range(1,5)]+list(combinations(range(1,5),2))
stats = Counter()
worst = {}
def test(E,weight):
    active = [all(E&m for m in C) for C in co]
    if not active[-1]:
        return
    n = E.bit_count()
    stats["rank-five orbits"] += 1
    stats["rank-five sets"] += weight
    rows = {}
    for T in ts:
        j = T[-1] if T else 0
        row = [0]*len(flat)
        for f,k in enumerate(ranks):
            if k<j or not active[f]:
                continue
            if k==j:
                row[f] = rows[T[:-1]][f] if T else 1
            else:
                row[f] = -sum(map(row.__getitem__,sub[f]))
        rows[T] = row
    B = {T:abs(row[-1]) for T,row in rows.items()}
    A = B[()]
    G = (A,sum(B[i,]-A for i in (1,2,3)),B[1,3]-B[1,]-B[3,]+A)
    D = G[1]**2-4*G[0]*G[2]
    stats["D < 0"] += int(D<0)
    def keep(key,value):
        rec = (value,n,E,G,D)
        if key not in worst or rec<worst[key]:
            worst[key]=rec
    keep("D",D)
    keep("D/g1^2",Fraction(D,G[1]**2))
    for i,j in combinations(range(1,5),2):
        m = B[i,]*B[j,]-A*B[i,j]
        stats["pair violations (all proper pairs)"] += int(m<0)
        keep((i,j),Fraction(B[i,]*B[j,],A*B[i,j]))
        if (i,j)!=(1,3):
            continue
        # Does either orientation admit the naive pointwise proof?
        # Lower-flat test uses exactly the rank-j grouping in the question.
        down0,downi = rows[()],rows[i,]
        badlower = any(A*abs(downi[f])>B[i,]*abs(down0[f])
                       for f,k in enumerate(ranks) if active[f] and k==j)
        up0,upj = [0]*len(flat),[0]*len(flat)
        for f in reversed(range(len(flat))):
            if not active[f]:
                continue
            k = ranks[f]
            up0[f] = 1 if k==5 else -sum(map(up0.__getitem__,sup[f]))
            if k<=j:
                upj[f] = up0[f] if k==j else -sum(map(upj.__getitem__,sup[f]))
        assert abs(up0[0])==A and abs(upj[0])==B[j,]
        assert sum(abs(downi[f]*up0[f]) for f,k in enumerate(ranks) if k==j)==B[i,j]
        badupper = any(A*abs(upj[f])>B[j,]*abs(up0[f])
                       for f,k in enumerate(ranks) if active[f] and k==i)
        stats[("pointwise failures: lower,upper",badlower,badupper)] += 1
        if badlower and badupper:
            keep("smallest obstruction to BOTH pointwise proofs",n)
    if D<0:
        print("DEFINING-INVERSE CHECK NEEDED",tuple(bits(E)),G,D,flush=True)

current = {0:1}
for k in range(16):
    assert sum(current.values())==comb(31,k)
    for E,weight in current.items():
        test(E,weight)
        test(full^E,weight)
    print("subset size",k,"GL orbits",len(current),"labelled mass",sum(current.values()),
          flush=True)
    if k==15:
        break
    cand = Counter()
    for E,w in current.items():
        for p in bits(full^E):
            cand[E|(1<<p)] += w
    groups = defaultdict(list)
    acc = Counter()
    for E,w in cand.items():
        key,pf = profile(E)
        for rep,dst in groups[key]:
            if isomorphic(pf,dst):
                acc[rep] += w
                break
        else:
            groups[key].append((E,pf))
            acc[E] += w
    assert all(v%(k+1)==0 for v in acc.values())
    current = {E:v//(k+1) for E,v in acc.items()}

# Independent count of spanning labelled sets by subspace inversion.
def gaussian(n,k):
    if k==0 or k==n:
        return 1
    return gaussian(n-1,k-1)+2**k*gaussian(n-1,k)
span_count = sum(gaussian(5,k)*(-1)**(5-k)*2**comb(5-k,2)*2**((1<<k)-1)
                 for k in range(6))
assert stats["rank-five sets"]==span_count
print("census",dict(stats))
for key,(value,n,E,G,D) in worst.items():
    print(key,"minimum",value,"n",n,"binary columns",tuple(bits(E)),"gamma",G,"D",D)
```
