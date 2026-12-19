```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
from random import Random

# Plant adversarial splits with disjoint coordinate spans. The 64 anchor
# terms are 20 tripled high masks and 1,2,3,4; the 55 outside terms are
# 18 tripled high masks and 0. Thus an exchange requires TWO zero sums.
rng = Random(170002)
def types(n):
    return [v for j in range(n) for v in
            (m << max(0, j-2) for m in range(1 << min(j,2), 2 << min(j,2)))]

pred = [[sum(((((s >> (2*i)) & 3) - ((t >> (2-i)) & 1)) % 4) << (2*i)
             for i in range(3)) for s in range(64)] for t in range(8)]

def zero_poly(H, low, n, exact=False):
    # Coefficient fields of 120 bits suffice even for all 119 indexed terms.
    w = 120 if exact else 1
    buckets = [[] for _ in range(n)]
    for v in list(H)*3 + list(low):
        j = max(0, v.bit_length()-1)
        buckets[j].append((v << 2) >> j)
    d = [1] + [0]*63
    for b in reversed(buckets):
        for t in b:
            if exact:
                d = [a + (d[p] << w) for a,p in zip(d,pred[t])]
            else:
                d = [a | (d[p] << 1) for a,p in zip(d,pred[t])]
        d = d[::4] + [0]*48
    return d[0]

def anchors(n):
    # Unrank exactly the supports whose 20 triples cancel the four low
    # terms: their unweighted incidence vector must equal sum(1,2,3,4).
    target = [sum((v >> j) & 1 for v in (1,2,3,4)) % 4 for j in range(n)]
    opts = []
    for j in range(n):
        U = [v for v in types(n) if v > 4 and v.bit_length() == j+1]
        opts.append([(h, len(h), sum((v >> max(j-1,0)) & 1 for v in h) if j>=1 else 0,
                      sum((v >> max(j-2,0)) & 1 for v in h) if j>=2 else 0)
                     for z in range(len(U)+1) for h in combinations(U,z)])
    def steps(j,k,c,d):
        for h,z,p,q in opts[j]:
            if z<=k and (c+z)%4 == target[j]:
                yield h,(j-1,k-z,(d+p)%4,q%4)
    @lru_cache(None)
    def f(j,k,c,d):
        if j<0: return int(k==c==d==0)
        if k>4*(j+1): return 0
        return sum(f(*nxt) for h,nxt in steps(j,k,c,d))
    root = n-1,20,0,0
    def get(i):
        st = root
        H = ()
        while st[0]>=0:
            for h,nxt in steps(*st):
                b = f(*nxt)
                if i < b:
                    H += h
                    st = nxt
                    break
                i -= b
            else:
                raise AssertionError
        return tuple(sorted(H))
    return f(*root),get

def by_length_signature(supports,low,n):
    result = {}
    for H in supports:
        a = zero_poly(H,low,n)
        if a in result:
            result[a][0] += 1
        else:
            result[a] = [1,H]
    return result

worst = None
for cut in range(8,12):
    na,get = anchors(cut)
    a_ids = range(na) if na <= 12000 else rng.sample(range(na),12000)
    As = by_length_signature((get(i) for i in a_ids), (1,2,3,4), cut)
    assert all((p >> 64) == 1 for p in As)
    top = types(17-cut)
    nb = comb(len(top),18)
    Bseq = (combinations(top,18) if nb<=35000 else
            (tuple(sorted(rng.sample(top,18))) for _ in range(4500)))
    Bs = by_length_signature(Bseq,(0,),17-cut)
    hist = Counter()
    for pa,(ca,ha) in As.items():
        for pb,(cb,hb) in Bs.items():
            ds = pa & (pb >> 4)
            x = (ds & -ds).bit_length()-1 if ds else 52
            hist[x] += ca*cb
            if worst is None or x>worst[0]:
                worst = x,cut,ha,hb
    print("cut",cut,"A tested/total",len(a_ids),na,"B tested/total",
          sum(v[0] for v in Bs.values()),nb,"signature counts",len(As),len(Bs),
          "minimum removal histogram",sorted(hist.items()),flush=True)
if worst is not None:
    x,cut,ha,hb = worst
    global_b = tuple(v << cut for v in hb)
    # Independent unrestricted indexed subset DP on the actual 119 terms.
    enc = zero_poly(ha+global_b,(0,1,2,3,4),17,True)
    mask = (1<<120)-1
    coeff = lambda p,j: (p >> (120*j)) & mask
    pa = zero_poly(ha,(1,2,3,4),cut,True)
    pb = zero_poly(hb,(0,),17-cut,True)
    E = [coeff(pa,i)*coeff(pb,i+4) for i in range(52)]
    assert sum(E) == coeff(enc,68)
    assert next((i for i,e in enumerate(E) if e),52) == x
    print("hardest: min x",x,"cut",cut,"tripled masks A",ha,
          "tripled masks B",global_b,"singletons A=(1,2,3,4), B=(0,)")
    print("indexed counts N64, N68, first nonzero exchange-count layers:",
          coeff(enc,64),coeff(enc,68),[(i,e) for i,e in enumerate(E) if e][:5])
```
