```python
from itertools import combinations
from collections import Counter
import numpy as np

# Attach BOTH remaining formal types to every surviving ten-type C4
# packet core. Their labels range independently over all 1024 points;
# they may coincide with each other or with any core point. A packet
# consists of 16 upstairs terms (equivalently eight reduced terms).
# Exactly ten types have >=48 upstairs terms. The other capacities
# at packet scale are independently 0,1,2. No kernel assumptions.

def subsets(cols):
    a = [0]
    for v in cols:
        a += [x ^ v for x in a]
    return a

FULL = (1 << 32)-1
codes = np.arange(1024, dtype=np.uint16)
def add(a,b):
    return a ^ b ^ (((a & b) & 31) << 5)
def neg(a):
    return a ^ ((a & 31) << 5)
assert np.all(add(codes,neg(codes)) == 0)

def parent_lifts(p):
    # Enumerate exactly the normalized high digits, with the six
    # affine basis values fixed to 0,e1,...,e5 also modulo 4.
    px = subsets(p)
    w = [s.bit_count() for s in range(1024)]
    layers = [set() for _ in range(11)]
    for s,x in enumerate(px):
        layers[w[s]].add(x)
    allowed = [FULL]*16
    for u,x in enumerate(px):
        if x or w[u]%2:
            continue
        carry = sum(((sum((p[i]>>j)&1 for i in range(10) if u>>i&1)//2)&1)<<j
                    for j in range(5))
        for t in (4,20):
            z = (t-w[u])//2
            if 0 <= z <= 10:
                for v in layers[z]:
                    allowed[u>>6] &= ~(1<<(carry^v))
    def visit(h,xs):
        if len(h) == 4:
            yield tuple(h)
            return
        k = len(xs)
        for v in range(32):
            new = [a^v for a in xs]
            if all(allowed[k+j] >> y & 1 for j,y in enumerate(new)):
                yield from visit(h+[v],xs+new)
    if allowed[0]&1:
        yield from visit([], [0])

def reachable(labels, caps):
    F = np.zeros((21,1024), dtype=bool)
    F[0,0] = True
    for a,c in zip(labels,caps):
        ix = add(codes,neg(a))
        for _ in range(c):
            F[1:] |= F[:-1][:,ix]
    return F

amounts = (np.zeros_like(codes),neg(codes),((codes&31)<<5))
targets = (4,20)
singles = Counter()
pairs = Counter()
parents = Counter()
example = {}
# These are the only parity orbits surviving the exhaustive ten-core
# search. Each represents 15 parity configurations after fixing a basis.
for extra,expected in [((7,11,13,14),204),((7,11,19,35),1)]:
    p = (0,1,2,4,8,16)+tuple(x>>1 for x in extra)
    hs = list(parent_lifts(p))
    assert len(hs) == expected
    for h in hs:
        g = tuple(x | (y<<5) for x,y in zip(p,(0,)*6+h))
        F = reachable(g,[3]*10)
        assert not any(F[t,0] for t in targets)
        one = [codes]
        for j in (1,2):
            ok = ~np.logical_or.reduce([F[t-j,amounts[j][one[-1]]] for t in targets])
            one.append(one[-1][ok])
        for a in range(3):
            singles[a] += 15*len(one[a])
            for b in range(a,3):
                X,Y = one[a],one[b]
                ok = np.ones((len(X),len(Y)),dtype=bool)
                for j in range(1,a+1):
                    for k in range(1,b+1):
                        ix = add(amounts[j][X,None],amounts[k][Y][None,:])
                        for t in targets:
                            ok &= ~F[t-j-k,ix]
                count = int(ok.sum())
                pairs[a,b] += 15*count
                parents[a,b] += 15*bool(count)
                if count and (a,b) not in example:
                    i = np.flatnonzero(ok)[0]
                    x,y = int(X[i//len(Y)]),int(Y[i%len(Y)])
                    check = reachable(g+(x,y),[3]*10+[a,b])
                    assert not any(check[t,0] for t in targets)
                    example[a,b] = (g,x,y)
    print("finished parity orbit:",extra,"mod4 parents:",len(hs),flush=True)

print("one-type extensions by packet capacity:",sorted(singles.items()))
for a,b in sorted(pairs):
    print("packet capacities of last two:",(a,b),
          "normalized parents admitting extension:",parents[a,b],"/ 3075",
          "ordered label pairs surviving:",pairs[a,b],"/",3075*1024**2,
          "first residual packet table (ten core labels, x, y):",example.get((a,b)))
```
