```python
from itertools import product, combinations_with_replacement
from collections import Counter
import numpy as np

# Thirteen full sites of affine rank seven: after contracting five full
# pairs, the remaining three full sites can be normalized to 0,e1,e2.
# Compute every target from ten picks, for every unordered six extra terms.
all25 = (1 << 25) - 1
rep = sum(1 << (25*i) for i in range(11))
limit = all25 * rep
initial = 0
for a,b,c in product(range(5), repeat=3):
    if a+b+c <= 10:
        initial |= 1 << (25*(a+b+c) + 5*b+c)
moves = []
for x,y in product(range(5), repeat=2):
    # Translation grouped by the four possible wrap corrections.
    masks = {}
    for i,j in product(range(5),repeat=2):
        delta = 5*((i+x)%5)+(j+y)%5 - (5*i+j)
        masks[delta] = masks.get(delta,0) | (1 << (5*i+j))
    moves.append([(m*rep,25+d) for d,m in masks.items()])
h13 = Counter()
ex13 = []
def rec(depth, start, dp, prefix):
    if depth == 6:
        miss = all25 ^ (dp >> 250)
        h13[miss.bit_count()] += 1
        if miss and len(ex13)<3:
            ex13.append((prefix,[divmod(i,5) for i in range(25) if miss>>i&1]))
        return
    for v in range(start,25):
        shifted = 0
        for mask,n in moves[v]:
            shifted |= (dp & mask) << n
        rec(depth+1,v,dp | (shifted & limit),prefix+(v,))
rec(0,0,initial,())
print("13-full residual test: #holes -> #unordered six-extra multisets",
      sorted(h13.items()),"failures (extra sites 5x+y, targets)",ex13,flush=True)
assert sum(h13.values()) == 593775

# Rank-four residual six-sets have a unique projective affine relation L.
# Compute *all* missed affine 2-flats for each capacity assignment and
# relation; no enumeration of lifts or assumption on the full sites.
# A quotient placement P factors through this rank-four support exactly
# when L @ P=0. Rank-two normalized P correspond bijectively to kernels.
plane = []
def build(rows,d):
    if len(rows)==6:
        if d==2: plane.append(rows)
        return
    if d==0: choices=[((0,0),0),((1,0),1)]
    elif d==1: choices=[((x,0),1) for x in range(5)]+[((0,1),2)]
    else: choices=[((x,y),2) for x,y in product(range(5),repeat=2)]
    for v,e in choices: build(rows+(v,),e)
build(((0,0),),0)
P=np.array(plane,dtype=np.int16)
assert len(P)==20306
rels=[]
for a in product(range(5),repeat=5):
    t=a+((-sum(a))%5,)
    if sum(v!=0 for v in t)>=3 and next(v for v in t if v)!=1: continue
    if sum(v!=0 for v in t)>=3: rels.append(t)
L=np.array(rels,dtype=np.int16)
profiles=[c for c in combinations_with_replacement(range(1,5),6) if sum(c)==18]
bits = np.left_shift(np.uint32(1),np.arange(25,dtype=np.uint32))
for caps in profiles:
    coeff=np.array([v for v in product(*(range(c+1) for c in caps)) if sum(v)==10],
                   dtype=np.int16).T.copy()
    ok5=np.ones(len(L),dtype=bool)
    for k in (1,2,3,4):
        v=(k*L)%5
        ok5 &= ~((v.sum(axis=1)==5) & (v<=caps).all(axis=1))
    holes=[]
    for i in range(0,len(P),256):
        B=P[i:i+256]
        s=5*((B[:,:,0]@coeff)%5)+(B[:,:,1]@coeff)%5
        holes.extend(25-int(m).bit_count() for m in np.bitwise_or.reduce(bits[s],axis=1))
    holes=np.array(holes,dtype=np.int32)
    bad=P[holes>0]
    valid=((bad[:,:,0]@L.T)%5==0) & ((bad[:,:,1]@L.T)%5==0)
    count=valid.sum(axis=0)
    missed=holes[holes>0]@valid
    # In a fixed labeled rank-four support there are 806 possible kernels
    # of rank-two maps. Zero bad kernels is a universal pairing certificate
    # whenever the full differences project onto their span modulo residuals.
    best=int(count[ok5].min())
    worst=int(count[ok5].max())
    j=next(j for j in range(len(L)) if ok5[j] and count[j]==worst)
    print("rank4 caps",caps,"N5-free labeled relations",int(ok5.sum()),
          "universally 2-flat blocking",int((ok5 & (count==0)).sum()),
          "bad-kernel range", (best,worst),"worst example relation",rels[j],
          "missed 2-flats in that example",int(missed[j]),flush=True)
```
