```python
from itertools import product
from functools import lru_cache
from math import prod
import numpy as np

profiles = [(3,5,5,8),(3,5,6,7),(3,6,6,6),(4,4,5,8),
            (4,4,6,7),(4,5,5,7),(4,5,6,6),(5,5,5,6)]
F = (1 << 25)-1
lin = np.array([q for q in product(range(5),repeat=4)
                if (q[0]*q[3]-q[1]*q[2])%5], dtype=np.int32)
a,b,c,d = lin.T
t = np.arange(25,dtype=np.int32)
lut = np.zeros((5,32,480,25),dtype=np.uint32)
for y in range(5):
    for pat in range(1,32):
        bit = pat & -pat
        x = bit.bit_length()-1
        dest = ((a*x+b*y)[:,None]+t%5)%5 + 5*(((c*x+d*y)[:,None]+t//5)%5)
        lut[y,pat] = lut[y,pat^bit] | (np.uint32(1) << dest.astype(np.uint32))
def images(m):
    return (lut[0,m&31] | lut[1,(m>>5)&31] | lut[2,(m>>10)&31] |
            lut[3,(m>>15)&31] | lut[4,m>>20])

# Generate every affine orbit by one-point augmentation. AGL is used only
# to organize shapes; all distinct orientations modulo translation are restored.
reps = [[0]]
for n in range(1,9):
    seen = np.zeros(1 << 25, dtype=bool)
    rr = []
    for m in reps[-1]:
        avail = F ^ m
        while avail:
            h = avail & -avail
            avail ^= h
            u = m | h
            if not seen[u]:
                ims = images(u)
                seen[ims] = True
                rr.append(int(ims.min()))
    reps.append(sorted(rr))
del seen
assert list(map(len,reps)) == [1,1,1,2,5,11,27,58,116]

cols = [sum(1<<p for p in range(25) if p%5<5-x) for x in range(5)]
def shift(m,p):
    x,y = p%5,5*(p//5)
    z = ((m & cols[x]) << x) | ((m & (F^cols[x])) >> (5-x))
    return ((z << y) & F) | (z >> (25-y))
@lru_cache(None)
def sums(m):
    dp = [1]
    while m:
        h = m & -m
        m ^= h
        p = h.bit_length()-1
        dp.append(0)
        for j in range(len(dp)-1,0,-1):
            dp[j] |= shift(dp[j-1],p)
    return tuple(dp)
lines = [[sum(1<<(x+5*y) for x,y in product(range(5),repeat=2)
              if (e*x+f*y)%5==r) for r in range(5)]
         for e,f in [(0,1)]+[(1,s) for s in range(5)]]
@lru_cache(None)
def widths(m):
    return tuple(sum(bool(m & l) for l in ls) for ls in lines)
@lru_cache(None)
def sizes(m):
    return np.array([s.bit_count() for s in sums(m)],dtype=np.int16)
@lru_cache(None)
def projections(m):
    return np.array([widths(s) for s in sums(m)],dtype=np.int16)
@lru_cache(None)
def oriented(m):
    return tuple(map(int,np.unique(images(m).min(axis=1))))

for p in profiles:
    js = np.array([j for j in product(*(range(k+1) for k in p))
                   if sum(j)==10 and len({v%2 for v in j})==1]).T
    ids = [list(reps[k]) for k in p]
    while True:
        C = [np.stack([sizes(m)[j] for m in row]) for row,j in zip(ids,js)]
        P = [np.stack([projections(m).min(axis=1)[j] for m in row])
             for row,j in zip(ids,js)]
        mc,mp = [c.min(axis=0) for c in C],[v.min(axis=0) for v in P]
        sc,sp = sum(mc),sum(mp)
        new = [[m for m,ok in zip(row,~((c+sc-x>=28)&(v+sp-y>=8)).any(axis=1))
                if ok] for row,c,v,x,y in zip(ids,C,P,mc,mp)]
        if new == ids:
            break
        ids = new
    CC = [{m:sizes(m)[j] for m in row} for row,j in zip(ids,js)]
    PP = [{m:projections(m).min(axis=1)[j] for m in row} for row,j in zip(ids,js)]

    @lru_cache(None)
    def signatures(i,m):
        # Group orientations only for this cardinality test. Record how many
        # actual translation classes each directional signature represents.
        ar = np.stack([projections(o)[js[i]] for o in oriented(m)])
        sig,weight = np.unique(ar,axis=0,return_counts=True)
        return sig,weight

    raw = affine = directional = tuples_left = 0
    worst = (0,())
    used = [set() for _ in p]
    for ms in product(*ids):
        if any(p[i]==p[i+1] and ms[i]>ms[i+1] for i in range(3)):
            continue
        need = sum(CC[i][m] for i,m in enumerate(ms))>=28
        if np.any(need & (sum(PP[i][m] for i,m in enumerate(ms))>=8)):
            continue
        affine += 1
        # A common GL change makes the anchor equal to its affine representative.
        anchor = max(range(4),key=lambda i:len(oriented(ms[i])))
        others = [i for i in range(4) if i!=anchor]
        mult = prod(len(oriented(ms[i])) for i in others)
        raw += mult
        if not need.any():
            cnt = mult
        else:
            others.sort(key=lambda i:len(signatures(i,ms[i])[1]))
            data,weights = [],[]
            for i in others:
                sig,w = signatures(i,ms[i])
                data.append(sig[:,need,:])
                weights.append(w)
            base = projections(ms[anchor])[js[anchor,need]]
            suffix = [None,None,None,np.zeros_like(base)]
            for k in (2,1,0):
                suffix[k] = suffix[k+1]+data[k].min(axis=0)
            def count(k,cur):
                vals = data[k]+cur
                # For every required count vector a proper total sumset needs
                # some common stabilizer direction with projected-width sum <=7.
                ok = ((vals+suffix[k+1]).min(axis=2)<=7).all(axis=1)
                if k==2:
                    return int(weights[k][ok].sum())
                return sum(int(weights[k][r])*count(k+1,vals[r])
                           for r in np.flatnonzero(ok))
            cnt = count(0,base)
        if cnt:
            directional += cnt
            tuples_left += 1
            worst = max(worst,(cnt,ms))
            for s,m in zip(used,ms):
                s.add(m)
    print(p, "affine tuples:",affine,"anchor-normalized orientations:",raw,
          "after directional test:",directional,"in affine tuples:",tuples_left,
          "largest contribution:",worst,flush=True)
    print(" participating affine representatives (25-bit masks):",
          [sorted(s) for s in used],flush=True)
    signatures.cache_clear()
```
