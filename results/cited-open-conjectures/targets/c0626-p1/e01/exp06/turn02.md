```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter, defaultdict

# Auxiliary obstruction: a pure n-zero, or a 3n-zero using no binary pairs.
# At the target length a pure n-zero suffices by D(G + C_n) = 4n-1.
# An auxiliary obstruction at q lifts to one at 2q by doubling all counts.
def layer_engine(q):
    n = 2*q
    N = q**4
    full = (1 << N)-1
    s = [q**i for i in range(4)]
    top = [((1 << d)-1) * (full // ((1 << (d*q))-1)) << ((q-1)*d)
           for d in s]
    bot = [a >> ((q-1)*d) for a,d in zip(top,s)]

    def shift(b,i,sign):
        d = s[i]
        if sign == 1:
            return ((b & (full ^ top[i])) << d) | ((b & top[i]) >> ((q-1)*d))
        return ((b & (full ^ bot[i])) >> d) | ((b & bot[i]) << ((q-1)*d))

    @lru_cache(maxsize=2048)
    def layers(a,side):
        if not a:
            return (1,)
        k = len(a)-1
        p = layers(a[:-1],0)
        for _ in range(a[-1]):
            if k == 0:
                v = p
            elif k < 5:
                v = tuple(shift(b,k-1,1) for b in p)
            else:
                def diagonal(b):
                    for i in range(4):
                        b = shift(b,i,-1 if side and i<2 else 1)
                    return b
                v = tuple(map(diagonal,p))
            p = (p[0],) + tuple(x|y for x,y in zip(p[1:],v)) + (v[-1],)
        return p

    @lru_cache(maxsize=12000)
    def profile(a,side):
        p = layers(a,side)
        return tuple(p[t] if t < len(p) else 0 for t in (0,n,2*n,3*n))
    return profile

def obstruction(h,l):
    if (h[1] | l[1]) & 1:
        return "pure n"
    if any(h[3-j] & l[j] for j in range(4)):
        return "3n at z=0"
    return None

p4 = layer_engine(4)
pools = [defaultdict(list),defaultdict(list)]
for a in product(range(8),repeat=6):
    if not (15 <= sum(a) <= 22 and sum(x>=4 for x in a)<=1):
        continue
    for side in range(2):
        p = p4(a,side)
        if not p[1]&1:
            pools[side][sum(a)].append((a,p))
bad4 = defaultdict(list)
for total in (37,38,39):
    trials = 0
    for s,aa in pools[0].items():
        for a,h in aa:
            for b,l in pools[1][total-s]:
                trials += 1
                if not any(h[3-j] & l[j] for j in range(4)):
                    bad4[total].append(a+b)
    print("q=4 ordinary capacity total, n-free trials, auxiliary-obstruction-free:",
          total,trials,len(bad4[total]),flush=True)
    print("first exceptions:",bad4[total][:3],flush=True)

# Every table of total >=39 at q=4 dominates one of total 39.
# For q=8 and ordinary total T in {85,86,87}, floor(c/2) has
# total >=37. Hence the smaller exceptions above suffice exhaustively.
assert not bad4[39]
p8 = layer_engine(8)
for total in (87,86,85):
    reasons = Counter()
    survivors = []
    for s in (37,38):
        r = total-2*s
        if not 0 <= r <= 12:
            continue
        masks = [tuple(int(i in I) for i in range(12))
                 for I in combinations(range(12),r)]
        for base in bad4[s]:
            for bits in masks:
                c = tuple(2*x+b for x,b in zip(base,bits))
                reason = obstruction(p8(c[:6],0),p8(c[6:],1))
                reasons[reason] += 1
                if reason is None:
                    survivors.append(c)
    print("q=8 ordinary capacity total, lift outcomes:",total,dict(reasons),flush=True)
    print("first exceptions:",survivors[:3],flush=True)
```
