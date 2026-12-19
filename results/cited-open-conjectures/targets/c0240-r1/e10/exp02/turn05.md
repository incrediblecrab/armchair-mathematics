```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

# Does matching ever help on a D attaining the original four-host maximum?
# Measure the gain over the heavier-side rule for every H, not just at a maximizer.
n = 25
U = (1 << n) - 1
D = (0, 1, 2, 3, 9, 10, 11, 17, 18, 20)
def mask(xs):
    return sum(1 << x for x in xs)
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b
def rot(m, s):
    s %= n
    return ((m << s) & U) | (m >> (n-s))

full = {}
for h in range(n):
    z = x = rot(mask(D), h)
    while True:
        full[x] = full.get(x, 0) | (1 << h)
        if x == 0:
            break
        x = (x-1) & z
counts = Counter(full.values())
M = sorted(counts)
N = len(M)
W = [counts[m] for m in M]
assert sum(w*m.bit_count() for m,w in zip(M,W)) == 25*1024

# Bitsets here index full host-mask classes, not points or shifts.
every = (1 << N) - 1
present = [mask(i for i,m in enumerate(M) if m >> j & 1) for j in range(n)]
planes = [mask(i for i,w in enumerate(W) if w >> j & 1)
          for j in range(max(W).bit_length())]
@lru_cache(maxsize=65536)
def wt(v):
    return sum((v & p).bit_count() << j for j,p in enumerate(planes))
def disjoint_classes(m):
    v = every
    for j in bits(m):
        v &= ~present[j]
    return v
conflict = list(map(disjoint_classes, M))

def network(left, right, cert=False):
    a,b = list(bits(left)),list(bits(right))
    sink = 1+len(a)+len(b)
    ii = [0]*len(a) + list(range(1+len(a),sink))
    jj = list(range(1,1+len(a))) + [sink]*len(b)
    cc = [W[i] for i in a+b]
    for i,x in enumerate(a,1):
        for j,y in enumerate(b,1+len(a)):
            if not (M[x] & M[y]):
                ii.append(i)
                jj.append(j)
                cc.append(1+len(full))
    cap = csr_matrix((cc,(ii,jj)),shape=(sink+1,sink+1),dtype="int32")
    f = maximum_flow(cap,0,sink)
    c = int(f.flow_value)
    if not cert:
        return c
    res = cap-f.flow
    res.eliminate_zeros()
    src = set(breadth_first_order(res,0,directed=True,return_predecessors=False))
    retained = (mask(v for i,v in enumerate(a,1) if i in src) |
                mask(v for j,v in enumerate(b,1+len(a)) if j not in src))
    assert wt(left | right)-wt(retained) == c
    return c,retained

@lru_cache(maxsize=65536)
def cover(L,R):
    if not L or not R:
        return 0
    if L.bit_count()>R.bit_count():
        L,R = R,L
    rows = [(i,conflict[i]&R) for i in bits(L)]
    if all(s==R for _,s in rows):
        return min(wt(L),wt(R))
    rows = [(i,s) for i,s in rows if s]
    if len(rows)<=6:
        # Either delete each left class, or retain it and delete its neighbors.
        states = [(0,0)]
        for i,s in rows:
            states = [(a+W[i],b) for a,b in states]+[(a,b|s) for a,b in states]
        return min(a+wt(b) for a,b in states)
    return network(L,R)

def orbits(k):
    seen = set()
    for xs in combinations(range(1,n),k-1):
        h = mask((0,)+xs)
        if h not in seen:
            seen.update(rot(h,-x) for x in (0,)+xs)
            yield (0,)+xs

for k in (4,6,8):
    r = k//2
    table = {}
    for xs in combinations(range(n),r):
        yes = no = every
        for x in xs:
            yes &= present[x]
            no &= ~present[x]
        table[mask(xs)] = yes,no
    def evaluate(H, cert=False):
        h = mask(H)
        Eclasses = ties = keep = loss = simpleloss = 0
        improved_pairs = []
        for tail in combinations(H[1:],r-1):
            a = (1 << H[0]) | mask(tail)
            b = h^a
            ya,na = table[a]
            yb,nb = table[b]
            Eclasses |= ya | yb
            L,R = ya&nb,yb&na
            ties |= L | R
            if L and R:
                c = cover(L,R)
                s = min(wt(L),wt(R))
                simpleloss += s
                loss += c
                if cert:
                    cc,ret = network(L,R,True)
                    assert cc==c
                    keep |= ret
                    if c<s:
                        improved_pairs.append((tuple(bits(a)),wt(L),wt(R),c))
            elif cert:
                keep |= L|R
        E = wt(Eclasses)
        if cert:
            keep |= Eclasses & ~ties
            ids = list(bits(keep))
            assert wt(keep)==E-loss and all(not (conflict[i]&keep) for i in ids)
            actual = {M[i] for i in ids}
            omissions = [x for x,m in full.items() if m in actual]
            assert len(omissions)==E-loss
            return E-loss,E-simpleloss,E,improved_pairs
        return E-loss,E-simpleloss,E

    hist = Counter()
    best = (-1,)
    best_gain = (-1,)
    for H in orbits(k):
        v,s,e = evaluate(H)
        hist[v-s] += 1
        best = max(best,(v,s,e,H))
        best_gain = max(best_gain,(v-s,v,s,e,H))
    assert sum(hist.values())*25 == comb(25,k)
    H = best_gain[-1]
    result = evaluate(H,True)
    assert result[:3]==best_gain[1:4]
    print("D",D,"k",k,"shift orbits",sum(hist.values()),
          "orbits improved",sum(hist.values())-hist[0],
          "best (optimum,heavier,eligible,H)",best,
          "largest gain (gain,optimum,heavier,eligible,H)",best_gain,
          "gain-producing pairs (side A,left weight,right weight,min cover)",
          result[-1],flush=True)
```
