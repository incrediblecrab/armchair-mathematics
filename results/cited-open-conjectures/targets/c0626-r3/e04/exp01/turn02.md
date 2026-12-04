```python
from itertools import product, combinations_with_replacement
from functools import lru_cache
from collections import Counter
import numpy as np

# Every min-cell-2 table with exactly two columns of capacity >=9
# has four columns identically 2. Permute the two large columns first.
# Their eight entries have total deficit 11 from 8. After permuting rows,
# the table dominates a box with its first two columns both t, sum(t)=21:
# sum_i min(x_i0,x_i1) >= 32-11. Test *all* these lower boxes.
# No guessed cell labels: for additive labels a_i+b_j in C_9^5, margins
# divisible by 3 give a linear map F_3^8 -> F_3^5 after dividing by 3.
# Its kernel has dimension >=3. Test whether any 3-space avoids ALL
# attained residues. Such a space is inconclusive, not a counterexample.

@lru_cache(None)
def compositions(total, caps):
    if not caps:
        return [()] if total == 0 else []
    return [(v,)+w for v in range(max(0,total-sum(caps[1:])),min(total,caps[0])+1)
            for w in compositions(total-v,caps[1:])]

weights = 3**np.arange(8,dtype=np.int32)
digit = (np.arange(6561)[:,None]//weights)%3
neg = ((-digit)%3)@weights
half = digit[:81,:4]
add4 = (((half[:,None,:]+half[None,:,:])%3)@weights[:4]).astype(np.int32)
def add(a,b):
    return add4[a%81,b%81]+81*add4[a//81,b//81]

row_masks = np.array([[(mask>>i)&1 for i in range(4)]
                      for mask in range(1,15)],dtype=np.int32)

def realized(x):
    rs = np.array(compositions(15,tuple(map(int,x.sum(1)//3))),dtype=np.int32)*3
    cs = np.array(compositions(15,tuple(map(int,x.sum(0)//3))),dtype=np.int32)*3
    hit = np.zeros(6561,dtype=bool)
    margins = 0
    if not len(rs) or not len(cs):
        return hit,margins
    needs = rs@row_masks.T
    caps = row_masks@x
    rid = (rs[:,:3]//3%3)@weights[:3]
    for c in cs:
        # Exact integral transportation cuts, after minimizing over
        # column subsets separately for each of the 14 proper row subsets.
        ok = (needs <= np.minimum(caps,c).sum(axis=1)).all(axis=1)
        margins += int(ok.sum())
        hit[rid[ok]+(c[:5]//3%3)@weights[3:]] = True
    return hit,margins

pivot = (digit!=0).argmax(axis=1)
head = digit[np.arange(6561),pivot]
def avoiding_space(hit):
    if hit[0]:
        return None,0,0
    bad = ~hit & ~hit[neg]
    lines = np.flatnonzero(bad & (head==1))
    planes = 0
    # Visit reduced row echelon bases, so no 3-space is skipped.
    for u in lines:
        vs = lines[(pivot[lines]>pivot[u]) & (digit[u,pivot[lines]]==0)]
        vs = vs[bad[add(u,vs)] & bad[add(neg[u],vs)]]
        for v in vs:
            planes += 1
            ws = lines[(pivot[lines]>pivot[v]) &
                       (digit[u,pivot[lines]]==0) & (digit[v,pivot[lines]]==0)]
            for p in (u,v,add(u,v),add(neg[u],v)):
                ws = ws[bad[add(p,ws)] & bad[add(neg[p],ws)]]
                if not len(ws):
                    break
            if len(ws):
                return digit[[u,v,ws[0]]].tolist(),len(lines),planes
    return None,len(lines),planes

boxes = {}
for t in combinations_with_replacement(range(2,9),4):
    if sum(t)!=21:
        continue
    x = np.array([[v,v,2,2,2,2] for v in t],dtype=np.int32)
    hit,margins = realized(x)
    space,lines,planes = avoiding_space(hit)
    boxes[t] = space is None
    print(t,"margin pairs",margins,"residue classes",int(hit.sum()),
          "missed projective points",lines,"planes visited",planes,
          "all rank-5 labels covered" if space is None else "possible avoiding kernel "+str(space),
          flush=True)

@lru_cache(None)
def covered(mins):
    return any(proved and all(a<=b for a,b in zip(t,mins)) for t,proved in boxes.items())

counts = Counter()
for d in compositions(11,(6,)*8):
    mins = tuple(sorted(8-max(d[2*i:2*i+2]) for i in range(4)))
    counts[covered(mins)] += 15  # choose the two distinguished columns
print("exact labelled two-active-column tables:",sum(counts.values()),
      "excluded by boxes:",counts[True],"unresolved by boxes:",counts[False])
```
