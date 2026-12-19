```python
from itertools import combinations
from math import gcd, comb
from collections import Counter
import numpy as np

def rot(x, h, p):
    return ((x << h) | (x >> (p-h))) & ((1 << p)-1)

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def rows(B, p):
    m = 35//p
    return tuple(sum(1 << (x % p) for x in B if x % m == j) for j in range(m))

# A possible explicit obstruction to the flag method, not to the conjecture.
bad = (0, 2, 15, 21)
for p in (5, 7):
    N = 1 << p
    ss = rows(bad, p)
    first, second = [], []
    def increments(U, V):
        return [sum(len({y & rot(s,h,p) for y in V}) >
                    len({y & rot(s,h,p) for y in U}) for s in ss) for h in range(p)]
    for x in range(1, N):
        a = increments([0], [0,x])
        if len(set(a)) == 1:
            first.append((x, a[0]))
            for y in range(1, N):
                if y < (x ^ y):
                    v = increments([0,x], [0,x,y,x^y])
                    if len(set(v)) == 1:
                        second.append((x,y,v[0]))
    assert first == [(N-1,3)] and not second
    print("B",bad,"p",p,"fiber masks",ss,
          "all cardinality-balanced first generators and k",first,
          "balanced second extensions",second,flush=True)

# Independent small-size audit: no quotienting the subspace lattice by
# rotations, no phase sieve and no lookup of a transposed certificate.
def lattice(p):
    N = 1 << p
    zero = [sum(1 << x for x in range(N) if not x & s) for s in range(N)]
    layer = [1]
    ranks, edges = [], []
    for d in range(p+1):
        ranks.append(np.fromiter(
            (d+1-(U & z).bit_count().bit_length() for U in layer for z in zero),
            dtype=np.uint8, count=len(layer)*N).reshape(-1,N))
        if d == p:
            break
        nxt, src, dst = {}, [], []
        for u,U in enumerate(layer):
            words = tuple(bits(U))
            remaining = ((1 << N)-1) ^ U
            while remaining:
                x = (remaining & -remaining).bit_length()-1
                coset = sum(1 << (x^y) for y in words)
                remaining ^= coset
                v = nxt.setdefault(U|coset, len(nxt))
                src.append(u)
                dst.append(v)
        edges.append((np.array(src,np.int32), np.array(dst,np.int32)))
        layer = list(nxt)
    assert sum(map(len,ranks)) == {5:374,7:29212}[p]
    return ranks, edges

def tight_table(m):
    tab = np.zeros((m+1,32),dtype=bool)
    bysize = Counter()
    typ = []
    for x in range(1 << m):
        r = min(rot(x,h,m) for h in range(m))
        k = x.bit_count()
        if x == r:
            typ.append(1 << bysize[k])
            bysize[k] += 1
        else:
            typ.append(typ[r])
    for k in range(m+1):
        maxima = list(1 << i for i in range(bysize[k]))
        if m == 7 and k in (3,4,5):
            maxima = {3:[6,27,29],4:[10,23,29],5:[3,5,6]}[k]
        for x in range(1,1 << bysize[k]):
            tab[k,x] = any(x & t == x for t in maxima)
    return typ, tab

data = {p:lattice(p) for p in (5,7)}
tables = {m:tight_table(m) for m in (5,7)}

def classify(B,p):
    m = 35//p
    rks, edges = data[p]
    typ, tight = tables[m]
    ss = rows(B,p)
    used = [j for j in range(m) if ss[j]]
    b = len(B)
    S = [[rot(ss[j],h,p) for h in range(p)] for j in used]
    # Three bits per occupied fiber encode joint restriction-rank profiles.
    lut = np.zeros(1 << (1+3*(len(used)-1)), dtype=np.uint8)
    for x in range(1 << len(used)):
        lut[sum(1 << (3*i) for i in bits(x))] = typ[sum(1 << used[i] for i in bits(x))]
    dp = np.array([2],np.uint8)
    prev = np.zeros((1,p),np.int32)
    prevtot = np.zeros(1,np.uint8)
    best = 0
    for (uu,vv),r in zip(edges,rks[1:]):
        total = np.zeros((len(r),p),np.uint8)
        sig = np.zeros((len(r),p),np.int32)
        for i,s in enumerate(S):
            rank = r[:,s]
            total += rank
            sig += rank.astype(np.int32) << (3*i)
        strict = (sig == sig[:,:1]).all(axis=1)
        balanced = (total == total[:,:1]).all(axis=1)
        new = np.zeros(len(r),np.uint8)
        new[vv[(dp[uu]==2) & strict[vv]]] = 2
        full = total[:,0] == b
        if np.any((new==2) & full):
            return 2
        if not best:
            i = np.flatnonzero((dp[uu]!=0) & balanced[vv] & (new[vv]==0))
            u,v = uu[i],vv[i]
            k = total[v,0] - prevtot[u]
            new[v[k<=1]] = 1
            keep = (k>=2) & (new[v]==0)
            u,v,k = u[keep],v[keep],k[keep]
            if len(v):
                types = np.bitwise_or.reduce(lut[sig[v]-prev[u]],axis=1)
                new[v[tight[k,types]]] = 1
            if np.any((new==1) & full):
                best = 1
        if best:
            new[new==1] = 0  # only a strict path can improve this result
        if not new.any():
            break
        dp,prev,prevtot = new,sig,total[:,0]
    return best

def reps(b):
    # Every orbit has a member containing 0; among these, the images are
    # precisely a*(B-x), x in B, a a unit. Check labeled orbit sizes too.
    units = [a for a in range(35) if gcd(a,35)==1]
    seen = set()
    for c in combinations(range(1,35),b-1):
        B = (0,)+c
        key = sum(1 << x for x in B)
        if key in seen:
            continue
        orb = {sum(1 << (a*(y-x)%35) for y in B) for a in units for x in B}
        seen.update(orb)
        assert len(orb)*35 % b == 0
        yield B,len(orb)*35//b
    assert len(seen) == comb(34,b-1)

for b, expected in [(4,(76,36,36,28,33,49,49)), (6,(1998,156,162,290,299,415,422))]:
    hist = Counter()
    mass = 0
    for B, sz in reps(b):
        pair = tuple(classify(B,p) for p in (5,7))
        hist[pair] += 1
        mass += sz
    assert mass == comb(35,b)
    count = lambda pred: sum(n for (v,w),n in hist.items() if pred(v,w))
    result = (sum(hist.values()),count(lambda v,w:v==2),count(lambda v,w:v>0),
              count(lambda v,w:w==2),count(lambda v,w:w>0),
              count(lambda v,w:max(v,w)==2),count(lambda v,w:max(v,w)>0))
    assert result == expected, (b,result,expected)
    print("unquotiented lattice audit: b, labeled mass, classes, strict5, relaxed5,",
          "strict7, relaxed7, strict union, relaxed union:",b,mass,*result,flush=True)
```
