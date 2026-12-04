```python
from itertools import combinations, product
from collections import Counter

# Cubic (s0,s1) <= (2,3), regular derivative with k=2 address bits.
# Pad to six exterior variables (nine variables in total). The four
# pivot-zero columns are 0,A,B,C. Both A and B have caps (1,2), hence
# at most two active variables by quadratic influence. The quadratic
# part of C equals that of A xor B (the mixed address difference is affine).
m = 6
U = (1 << (1 << m)) - 1
X = [sum(1 << z for z in range(1 << m) if z >> j & 1) for j in range(m)]
def delta(H,j):
    step = 1 << j
    low = (H ^ (H >> step)) & (U ^ X[j])
    return low | (low << step)

from functools import lru_cache
@lru_cache(None)
def ext(H):
    ge = [U,0,0,0]
    active = 0
    for j in range(m):
        d = delta(H,j)
        if d: active |= 1 << j
        for t in (3,2,1): ge[t] |= ge[t-1] & d
    return active,ge

# Derive the entire (1,2) domain on supports of size <=2 rather than
# assuming a classification. Normalize A only under signed permutations.
sm = set()
for i,j in combinations(range(m),2):
    for bits in range(16):
        h = sum(1 << z for z in range(1<<m)
                if bits >> (((z>>i)&1) + 2*((z>>j)&1)) & 1)
        if not (ext(h)[1][2] & (U ^ h)) and not ext(h)[1][3]:
            sm.add(h)
Arows = [0,U,X[0],X[0]&X[1]]
assert all(a in sm for a in Arows) and len(sm)==2+2*m+4*(m*(m-1)//2)
aff = [0]
for x in X: aff += [h^x for h in aff]
aff += [h^U for h in aff]

room = {}
for a,b,c in product(range(2),repeat=3):
    f = [0,a,b,c]
    r = [8]*4
    for h in (f,[1,a,b,c]):
        for i in range(4):
            used = (i==0) + (h[i]^h[i^1]) + (h[i]^h[i^2])
            r[i] = min(r[i],2+h[i]-used)
    room[a,b,c] = r

hist = Counter()
examples = {}
for A,B in product(Arows,sm):
    for L in aff:
        C=A^B^L
        cols=(0,A,B,C)
        if ext(C)[1][3]: continue
        act = ext(A)[0]|ext(B)[0]|ext(C)[0]
        n=3+act.bit_count()
        ok=True
        for bits,r in room.items():
            where=U
            for v,H in zip(bits,cols[1:]): where &= H if v else U^H
            if where and any(c<0 or (c<3 and where & ext(H)[1][c+1])
                             for c,H in zip(r,cols)):
                ok=False
                break
        if ok:
            hist[n]+=1
            if n not in examples: examples[n]=(A,B,C)
print("k=2 cubic survivors by active dimension (A-normalized):",sorted(hist.items()))
for n,(A,B,C) in sorted(examples.items()):
    if n>=7: print("example",n,tuple(map(hex,(A,B,C))))
```
