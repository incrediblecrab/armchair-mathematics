```python
# Independent replay of the bounded-multiplicity certificate. Keep all
# anchored halves, including equivalent ones; no orbit catalogue is needed.
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb
import numpy as np
from sympy import Matrix

V = range(49)
ALL = (1 << 49) - 1
bit = [1 << g for g in V]
neg = [(-g % 7) + 7 * (-(g // 7) % 7) for g in V]
neg2 = [(-2*g % 7) + 7 * (-2*(g // 7) % 7) for g in V]
M = [sum(bit[g] for g in V if g % 7 + x < 7) for x in range(7)]
shifts = [(g%7, 7-g%7, M[g%7], ALL ^ M[g%7], g//7*7, 49-g//7*7) for g in V]

def shift(v, g):
    x, X, mask, wrap, y, Y = shifts[g]
    w = ((v & mask) << x) | ((v & wrap) >> X)
    return ((w << y) & ALL) | (w >> Y)

def extend(d, g):
    return [1] + [v | shift(u,g) for u,v in zip(d,d[1:])]

def halves(s=(), last=6, prev=-1, used=0, flat=True, d=(1,0,0,0,0,0,0)):
    n = len(s)
    if n == 12:
        yield bytes(sorted(s))
        return
    hi = 0 if not n else 1 if used.bit_count()==1 else 7 if flat else 48
    for m in range(min(last,12-n),0,-1):
        lo = max(0, prev+1 if m==last else 0)
        for g in range(lo,hi+1):
            if used & bit[g]:
                continue
            e = d
            for _ in range(m):
                e = extend(e,g)
            if e[(n+m)//2].bit_count() <= 24:
                yield from halves(s+(g,)*m,m,g,used|bit[g],flat and g<7,e)

stats = Counter()
def cut(d,left):
    if d[14] & 1:
        return True
    return any(ALL in d[t-left:t+1] for t in (12,14))

def close(d,left,sites):
    stats["open_nodes"] += 1
    assert left > 0, "bounded survivor"
    # Each retained site has one or two available additional copies.
    # Rule it out permanently if even one copy prevents every completion.
    m = (25-left)//2
    choices = []
    capacity = 0
    for g,h in sites:
        if d[13] & bit[neg[g]]:
            continue
        if d[m] | shift(d[m-1],g) == ALL:
            continue
        if h==2 and d[12] & bit[neg2[g]]:
            h = 1
        choices.append((g,h))
        capacity += h
    if capacity < left:
        stats["capacity_leaves"] += 1
        return
    for i,(g,h) in enumerate(choices):
        if capacity < left:
            break
        capacity -= h
        e = d
        for j in range(1,min(h,left)+1):
            e = extend(e,g)
            if cut(e,left-j):
                break
            if capacity >= left-j:
                close(e,left-j,choices[i+1:])

anchors = sorted(halves())
assert len(anchors)==len(set(anchors))==8881
for a in anchors:
    h = Counter(a)
    d = [1]+[0]*14
    sites = []
    for g in V:
        lo = max(0,2*h[g]-1)
        hi = min(11,2*h[g]+1)
        for _ in range(lo):
            d = extend(d,g)
        if hi>lo:
            sites.append((g,hi-lo))
    if cut(d,len(h)):
        stats["root_cuts"] += 1
    else:
        close(d,len(h),sites)
print("uncanonicalized anchored halves:",len(anchors),
      "SHA256:",sha256(b''.join(anchors)).hexdigest())
print("replay certificate:",dict(stats),"survivors:",0)

quads = [J for J in combinations(range(1,8),4) if J[0]^J[1]^J[2]^J[3]==0]
A = Matrix([[int(i in J) for i in range(1,8)] for J in quads])
print("quadruple determinant:",A.det(),"; triple counts by XOR:",
      sorted(Counter(a^b^c for a,b,c in combinations(range(1,8),3)).items()))

# Exact indexed coefficients in invariant-factor coordinates, without pairing.
def N(S,k):
    assert comb(len(S),len(S)//2)<2**63
    b = np.zeros((k+1,2,14,14),dtype=np.int64)
    b[0,0,0,0] = 1
    for g in S:
        b[1:] += np.roll(b[:-1],g,axis=(1,2,3))
    assert int(b[k].sum())==comb(len(S),k)
    return int(b[k,0,0,0])

o = (0,0,0)
T = [(1,0,0)] + [(0,1,0)]*13 + [(0,0,1)]*13
for S,k in [([o]*13+T+[(1,1,1)],14),([o]*27+T,28),([o]*28+T,28)]:
    print("full group: length",len(S),"k",k,"indexed N =",N(S,k))
```
