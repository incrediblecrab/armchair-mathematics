```python
from itertools import combinations_with_replacement
from collections import Counter
from fractions import Fraction as F
from math import comb
from scipy.optimize import linprog
import numpy as np

def hinges(values):
    return tuple(sum(max(abs(x)-j, 0) for x in values) for j in range(10))

def equalized(n, s):
    q, r = divmod(s, n)
    return [q]*(n-r) + [q+1]*r

cuts = {}
for a in combinations_with_replacement(range(6), 5):
    t = sum(a)
    if not (3 <= t <= 12 and 2*max(a) <= t and 2*(5-min(a)) <= 25-t):
        continue
    M = sum(i*(5-i) for i in a)
    z = t*(25-t)-3*M
    assert z % 2 == 0
    s = max(0, z//2)
    cuts[a] = hinges(equalized(t, s) + equalized(25-t, s))

edges = [(u, v, (v//5-u//5)%5 <= 2)
         for u in range(25) for v in range(u+1, 25) if u//5 != v//5]
bits = [1 << i for i in range(25)]
def members(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def hall_minimum(types):
    # 0=P=X\Y, 1=S=X intersect Y, 2=Q=Y\X, 3=R=outside.
    # Between different non-R types the higher type is the forced tail.
    adj, fixed = [0]*25, [0]*25
    for u,v,forward in edges:
        a,b = types[u],types[v]
        if a != b and a != 3 and b != 3:
            fixed[u if a>b else v] += 1
        elif forward:
            adj[u] |= bits[v]
        else:
            adj[v] |= bits[u]
    d = [f + row.bit_count() for f,row in zip(fixed,adj)]
    # Integral min-cost flow: each free edge sends one unit to its tail.
    # Cancel negative residual cycles for squared degree cost. Such a cycle
    # exchanges a unit along a free directed path from degree h to <= h-2.
    while True:
        changed = False
        for u in sorted(range(25), key=d.__getitem__, reverse=True):
            low = sum(bits[v] for v in range(25) if d[v]+2 <= d[u])
            if not low:
                break
            layers = [bits[u]]
            seen = bits[u]
            while layers[-1]:
                nxt = 0
                for w in members(layers[-1]):
                    nxt |= adj[w]
                nxt &= ~seen
                if nxt & low:
                    v = next(members(nxt & low))
                    d[u] -= 1
                    d[v] += 1
                    for layer in reversed(layers):
                        w = next(w for w in members(layer) if adj[w] & bits[v])
                        adj[w] ^= bits[v]
                        adj[v] |= bits[w]
                        v = w
                    assert v == u
                    changed = True
                    break
                seen |= nxt
                layers.append(nxt)
            if changed:
                break
        if not changed:
            break
    assert d == [f + row.bit_count() for f,row in zip(fixed,adj)]
    assert sum(d) == 250
    # At termination every free residual path has endpoint degree drop <=1;
    # hence it has nonnegative exchange cost for *every* convex degree cost.
    return hinges([v-10 for v in d])

hall = Counter()
by_s = Counter()
pairs = [(r,p) for r in range(5) for p in range(6-r)]
others = list(combinations_with_replacement(pairs, 4))
for s in range(1,6):
    for four in others:
        r0 = s-1-sum(r for r,p in four)
        if not 0 <= r0 <= 5-s:
            continue
        for p0 in range(6-s-r0):
            q0 = 5-s-r0-p0
            rev = tuple(sorted((r,5-r-p) for r,p in four))
            if (p0,four) > (q0,rev):
                continue
            types = [0]*p0 + [1]*s + [2]*q0 + [3]*r0
            for r,p in four:
                types += [0]*p + [2]*(5-r-p) + [3]*r
            hall[hall_minimum(types)] += 1
            by_s[s] += 1
print("Hall templates modulo reversal by intersection size:", sorted(by_s.items()),
      "distinct hinge rows:", len(hall), "cut profiles:", len(cuts), flush=True)

mu = tuple(F(25*sum(comb(20,b)*max(abs(b-10)-j,0) for b in range(21)),2**20)
           for j in range(10))
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def fit(rows):
    rows = sorted(set(rows))
    lp = linprog(np.array(mu,float), A_ub=-np.array(rows,float),
                 b_ub=-np.ones(len(rows)), bounds=(0,None), method="highs")
    assert lp.success, lp.message
    rat = lambda x: F(float(x)).limit_denominator(10**7)
    h = tuple(map(rat,lp.x))
    dual = [(rows[i],rat(-y)) for i,y in enumerate(lp.ineqlin.marginals) if y < -1e-10]
    assert min(h)>=0 and min(dot(r,h) for r in rows)>=1
    assert all(y>=0 for r,y in dual)
    assert all(sum(y*r[j] for r,y in dual)<=mu[j] for j in range(10))
    obj = dot(mu,h)
    assert sum(y for r,y in dual)==obj
    W = [sum(max(i-j,0)*h[j] for j in range(10)) for i in range(11)]
    return obj, W, h

for mint in (3,4,5,6,13):
    obj,W,h = fit(list(hall) + [v for a,v in cuts.items() if sum(a)>=mint])
    bad = [(a,str(dot(v,h))) for a,v in cuts.items() if dot(v,h)<1]
    print("minimum cut size included:",mint,"exact optimum:",str(obj),
          "W:",",".join(map(str,W)),"omitted failing profiles:",len(bad),
          "first 16:",bad[:16],flush=True)
    if obj < 1:
        break
```
