```python
from collections import Counter, defaultdict
from itertools import product
from math import comb
import numpy as np

# Index h=x+8v denotes (x,2v) in H. Outside index h denotes (x,2v+1).
U = (1 << 32) - 1
add = [[((a+b) & 7) + 8*(((a >> 3)+(b >> 3)) & 3)
        for b in range(32)] for a in range(32)]
neg = [((-a) & 7) + 8*((-(a >> 3)) & 3) for a in range(32)]
stay = [0x01010101*((1 << (8-i))-1) for i in range(8)]

def move(m, a):
    x, v = a & 7, a & 24
    r = ((m & stay[x]) << x) | ((m & (U ^ stay[x])) >> (8-x))
    return ((r << v) & U) | (r >> (32-v))

def indices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

negbyte = [[sum(1 << neg[8*r+i] for i in indices(m)) for m in range(256)]
           for r in range(4)]

def negative(m):
    return (negbyte[0][m & 255] | negbyte[1][(m >> 8) & 255] |
            negbyte[2][(m >> 16) & 255] | negbyte[3][m >> 24])

assert all(move(1 << b, a) == 1 << add[a][b]
           and negative(1 << b) == 1 << neg[b]
           for a in range(32) for b in range(32))

def sumsets(mask):
    s = [1] + [0]*8
    for i, a in enumerate(indices(mask), 1):
        for j in range(min(i, 8), 0, -1):
            s[j] |= move(s[j-1], a)
    return s

# On H: (x,v) -> (ax+2bv,cx+dv)+t. Every map extends to G by
# (x,y) -> (ax+by,2cx+dy)+(t_x,2t_v); its determinant is odd.
params = list(product((1,3,5,7), range(4), range(4), (1,3)))
L = len(params)
lin = np.array([[((a*(h & 7)+2*b*(h >> 3)) & 7)
                 + 8*((c*(h & 7)+d*(h >> 3)) & 3)
                 for a,b,c,d in params] for h in range(32)], dtype=np.uint8)
assert len({col.tobytes() for col in lin.T}) == L == 128
A = np.array(add, dtype=np.uint8)
images = np.concatenate([A[lin,t] for t in range(32)], axis=1)
assert np.all(np.sort(images, axis=0) == np.arange(32)[:,None])
bits = np.left_shift(np.uint32(1), images.astype(np.uint32))
lut = np.zeros((4,256,32*L), dtype=np.uint32)
for r in range(4):
    for i in range(8):
        k = 1 << i
        lut[r,k:2*k] = lut[r,:k] | bits[8*r+i]

def quotient(raw, root=False):
    end = L if root else 32*L
    reps, sizes = [], Counter()
    while raw:
        m = raw.pop()
        im = (lut[0,m & 255,:end] | lut[1,(m >> 8) & 255,:end] |
              lut[2,(m >> 16) & 255,:end] | lut[3,m >> 24,:end])
        stab = int(np.count_nonzero(im == m))
        assert stab > 0 and end % stab == 0
        weight = (32*L)//stab
        raw.difference_update(im.tolist())
        reps.append((m, weight))
        sizes[weight] += 1
    return reps, sizes

# For nine points, deleting one gives zero precisely when that point
# equals the total. Subtract the total from every point: the new total
# is zero, the normalized set is unique, and it must omit the origin.
def half(lo, hi):
    masks = [(0,0,0)]
    for h in range(lo,hi):
        masks += [(k+1, add[s][h], m | (1 << h)) for k,s,m in masks if k < 9]
    by = defaultdict(list)
    for k,s,m in masks:
        by[k,s].append(m)
    return by

left, right = half(1,16), half(16,32)
raw = set()
for (k,s), ms in left.items():
    rs = right.get((9-k,neg[s]), ())
    raw.update(m | n for m in ms for n in rs)
normalized = len(raw)
# Cross-check using all zero-sum 8-sets, with or without the origin.
z8 = sum(len(ms)*(len(right.get((8-k,neg[s]),())) +
                   len(right.get((7-k,neg[s]),())))
         for (k,s),ms in left.items())
assert 32*normalized + 24*z8 == comb(32,9)
del left, right
print("normalized roots, labelled roots, all zero-sum 8-sets in H:",
      normalized, 32*normalized, z8, flush=True)

def outside(s, need):
    if need == 0:
        return 0
    # bad[j] is forbidden for sums of j outside INDICES, with the
    # common displacement j*(0,1) of their actual coordinates removed.
    bad = {j: move(negative(s[8-j]), 8*((-(j//2)) & 3))
           for j in range(2, min(8,need)+1, 2)}
    if need == 1:
        return 1
    allowed = U ^ bad[2]
    if allowed.bit_count() < need-1:
        return None
    adj = [move(allowed, neg[b]) & ~(1 << b) for b in range(32)]

    def clique(chosen, cand, sums, depth):
        if depth == need:
            return chosen
        while cand.bit_count() >= need-depth:
            bit = cand & -cand
            cand ^= bit
            b = bit.bit_length()-1
            rest = cand & adj[b]
            if rest.bit_count() < need-depth-1:
                continue
            new = sums.copy()
            for j in range(1, min(8,depth+1)+1):
                new[j] |= move(sums[j-1], b)
            if any(new[j] & forbidden for j,forbidden in bad.items() if j >= 4):
                continue
            hit = clique(chosen | bit, rest, new, depth+1)
            if hit is not None:
                return hit
        return None

    return clique(0, U, [1]+[0]*8, 0)

def certificate(points):
    d = [[0]*64 for _ in range(9)]
    d[0][0] = 1
    for x,y in points:
        for j in range(8,0,-1):
            for h,val in enumerate(d[j-1]):
                d[j][((h+x) & 7)+8*(((h >> 3)+y) & 7)] += val
    assert sum(d[8]) == comb(len(points),8)
    return d[8][0]

assert certificate([(x,y) for y in (0,1) for x in range(8)]) == 0
expected = 32*normalized
for k in range(9,18):
    reps, hist = quotient(raw, root=(k == 9))
    labelled = sum(w for _,w in reps)
    assert labelled == expected, (k,labelled,expected)
    raw = set()
    incidence = 0
    for p,w in reps:
        s = sumsets(p)
        assert not s[8] & 1
        q = outside(s, 17-k)
        if q is not None:
            pts = ([(h & 7,2*(h >> 3)) for h in indices(p)] +
                   [(h & 7,2*(h >> 3)+1) for h in indices(q)])
            assert len(pts) == len(set(pts)) == 17
            z = certificate(pts)
            assert z == 0
            print("COUNTEREXAMPLE:", pts, "D8(0) =", z, flush=True)
            break
        if k < 17:
            growth = U & ~(p | negative(s[7]))
            incidence += w*growth.bit_count()
            raw.update(p | (1 << h) for h in indices(growth))
    else:
        print("|P|", k, "orbits", len(reps), "labelled", labelled,
              "orbit_size:frequency", sorted(hist.items()), "17-completions", 0,
              "labelled one-point growth incidences", incidence, flush=True)
        assert incidence % (k+1) == 0
        expected = incidence//(k+1)
        continue
    break
```
