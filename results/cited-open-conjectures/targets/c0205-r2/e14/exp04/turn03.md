```python
from itertools import combinations, product
from collections import Counter
import random
import numpy as np

starts = (0,0,2,3,4,4,5,7,8,9,10,11,12,13)
lengths = (4,5,4,4,4,5,5,5,5,5,4,4,4,5)
seed = [{(s+t) % 14 for t in range(d)} for s,d in zip(starts,lengths)]
cs = [sum(j in a for a in seed) for j in range(14)]
hr,lr = ([i for i in range(14) if lengths[i] == d] for d in (5,4))
hc,lc = ([j for j in range(14) if cs[j] == d] for d in (5,4))
H0 = {(i,j) for i in range(7) for j in range(7) if hc[j] in seed[hr[i]]}
F0 = {(i,j) for i in range(7) for j in range(7) if lc[j] in seed[lr[i]]}
squares = [[e for e in sorted(H0) if starts[hr[e[0]]] in rs and hc[e[1]] in js]
           for rs,js in [((0,13),(0,3)),((8,9),(11,12))]]
assert list(map(len,squares)) == [4,4] and len(F0) == 8

# A critical cell e=(i,j) in one expanding filling has a rectangle
# L_e x R_e containing only e, with |L_e|+|R_e|=14-3+1=12.
# For a common head j the L_e are disjoint (paper, Lemma 2.1);
# for a common tail i the R_e are disjoint. Thus each additional row
# in L_e beyond i consumes a DISTINCT zero in augmented column j.
# Likewise each additional column in R_e beyond j consumes a distinct
# zero in augmented row i. These are two separately counted resources.
# This gives a joint infeasibility certificate independent of the refill.
def packing_certificate(H):
    heads = {j for i,j in H}
    tails = {i for i,j in H}
    demand = sum((14-3+1)-2 for _ in H)
    head_supply = sum(14-cs[hc[j]] for j in heads)
    tail_supply = sum(14-lengths[hr[i]] for i in tails)
    return demand,head_supply,tail_supply

def masks(edges):
    return [sum(1<<j for i,j in edges if i==r) for r in range(7)]

def trans(rows):
    return [sum((r>>j&1)<<i for i,r in enumerate(rows)) for j in range(7)]

# Positive control: construct actual mixed fillings with the required
# margins and a mixed perfect diagonal. No random failure is an exclusion.
rng = random.Random(261014979)
def fill(rd,cd):
    order = sorted(range(7), key=lambda i:(-rd[i],rng.random()))
    rem = cd.copy()
    rows = [0]*7
    for i in order:
        top = sorted(range(7), key=lambda j:(-rem[j],rng.random()))[:rd[i]]
        assert all(rem[j]>0 for j in top)
        for j in top:
            rows[i] |= 1<<j
            rem[j] -= 1
    assert not any(rem)
    for _ in range(35):
        a,b = rng.sample(range(7),2)
        x,y = rows[a]&~rows[b],rows[b]&~rows[a]
        if x and y:
            c = rng.choice([1<<j for j in range(7) if x>>j&1])
            d = rng.choice([1<<j for j in range(7) if y>>j&1])
            rows[a] ^= c|d
            rows[b] ^= c|d
    return rows

def perfect(rows):
    owner = [-1]*7
    def add(i,seen):
        for j in range(7):
            if rows[i]>>j&1 and j not in seen:
                seen.add(j)
                if owner[j]<0 or add(owner[j],seen):
                    owner[j] = i
                    return True
        return False
    return all(add(i,set()) for i in range(7))

pc = np.array([x.bit_count() for x in range(1<<14)],dtype=np.uint8)
threshold = np.minimum(14,pc+3)
def expanding(rows):
    u = np.empty(1<<14,dtype=np.uint16)
    u[0] = 0
    for i,a in enumerate(rows):
        m = 1<<i
        u[m:2*m] = u[:m] | a
    return bool(np.all(pc[u[1:]] >= threshold[1:]))

certs = Counter()
controls = 0
attempts = Counter()
for h1,h2 in product(*squares):
    H = H0-{h1,h2}
    h = masks(H)
    ht = trans(h)
    assert len(H)==13
    for removed in combinations(sorted(F0),2):
        F = F0-set(removed)
        f = masks(F)
        ft = trans(f)
        cert = packing_certificate(H)
        certs[cert] += 1
        demand,head_supply,tail_supply = cert
        assert demand > head_supply+tail_supply
        pr = [4-x.bit_count() for x in f]
        pcol = [5-x.bit_count() for x in ht]
        qr = [5-x.bit_count() for x in h]
        qcol = [4-x.bit_count() for x in ft]
        for trial in range(1,151):
            P,Q = fill(pr,pcol),fill(qr,qcol)
            if not (perfect(P) and perfect(Q)):
                continue
            rows = [(p<<7)|b for p,b in zip(P,f)]+[(a<<7)|q for a,q in zip(h,Q)]
            if expanding(rows):
                controls += 1
                attempts[trial] += 1
                break

assert sum(certs.values())==448
print("joint packing certificate (required, head supply, tail supply): labeled counts",
      dict(certs))
print("block pairs with a mixed perfect diagonal and an explicitly found expanding filling:",
      controls, "/ 448", "largest successful trial:",max(attempts,default=0))
print("block pairs admitting one expanding filling with all 13 tree cells critical:",
      sum(m for (d,a,b),m in certs.items() if d<=a+b),
      "(every pair has a strict packing contradiction)")
```
