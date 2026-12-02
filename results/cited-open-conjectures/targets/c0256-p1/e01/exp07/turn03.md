```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from math import prod

# Exhaust all choices with at most one partially filled ODD label.
# The other 11 odd labels are full or empty; the even labels are unrestricted.
# A partial label gets any consecutive low block, any cyclic high interval,
# and, in the second pass, any slope modulo H.
def experiment(B, H):
    N, M = 8*B*H, 4*B*H
    S, T = 21*N//64, 19*N//64+1
    need = 3*T - 2*(M-S) - (M-1)
    labels = [(r,j) for r in (1,3,5,7) for j in range(3)]
    def point(r,u,v):
        return ((r + 8*(u + 3*B*v)) % N)//2
    lows = [list(range(j,B,3)) for r,j in labels]
    whole = [sum(1 << point(r,u,v) for u in us for v in range(H))
             for (r,j),us in zip(labels,lows)]
    areas = [f.bit_count() for f in whole]
    assert sum(areas) == M
    @lru_cache(None)
    def shapes(i, area, shear):
        r,j = labels[i]
        us = lows[i]
        out = set()
        for w in range(1,len(us)+1):
            h, rem = divmod(area,w)
            if rem or not 1 <= h <= H:
                continue
            for start in range(len(us)-w+1):
                for slope in range(H if shear and h < H and w > 1 else 1):
                    for v0 in range(H if h < H else 1):
                        mask = sum(1 << point(r,u,(v0+slope*t+k)%H)
                                   for t,u in enumerate(us[start:start+w])
                                   for k in range(h))
                        out.add(mask)
        return out
    def allowed(O, dirs):
        oo = O | (O << M)
        return [a for a in dirs if not O & (oo >> a) & (oo >> (2*a))]
    dirs = range(1,M//2)
    fullcases = []
    for f in range(1<<12):
        ids = [i for i in range(12) if (f>>i)&1]
        left = S-sum(areas[i] for i in ids)
        if left < 0:
            continue
        partials = [None] if left == 0 else [
            i for i in range(12) if not (f>>i)&1 and left < areas[i]
            and any(left%w == 0 and left//w <= H for w in range(1,len(lows[i])+1))]
        if partials:
            core = sum(whole[i] for i in ids)
            fullcases.append((core,allowed(core,dirs),left,partials))
    for shear in (False,True):
        total = pruned = tested = passed = 0
        best_survivor = None
        for core,ds,left,partials in fullcases:
            for i in partials:
                masks = (0,) if i is None else shapes(i,left,shear)
                total += len(masks)
                if 2*len(ds) < need:
                    pruned += len(masks)
                    continue
                for m in masks:
                    O = core|m
                    d = allowed(O,ds)
                    tested += 1
                    if 2*len(d) >= need:
                        passed += 1
                        if best_survivor is None or 2*len(d)>best_survivor[0]:
                            best_survivor = (2*len(d),hex(O))
        print("B,H",B,H,"shear",shear,"target",S,T,"required |D|",need,
              "distinct O, rejected by full core, individually checked, surviving:",
              total,pruned,tested,passed,"best survivor",best_survivor,flush=True)

# Exact factored ordered cube counter. q=r+8u; the selected high digits
# above q form mask V[q]. Group low triples by their seven shifted masks.
def factor_count(B,H,V):
    Q = 8*B
    full = (1<<H)-1
    inv = pow(3,-1,H)
    def shift(mask,k):
        k %= H
        return ((mask >> k)|(mask << (H-k))) & full
    def subset_mask(s):
        return shift(V[s%Q], inv*(s//Q))
    hist = Counter()
    for a,b,c in combinations_with_replacement([q for q in range(Q) if V[q]],3):
        key = tuple(map(subset_mask,(a,b,c,a+b,a+c,b+c,a+b+c)))
        if all(key):
            hist[key] += 1 if a==c else 3 if a==b or b==c else 6
    result = 0
    for (X,Y,Z,XY,XZ,YZ,XYZ), low_count in hist.items():
        high_count = 0
        for v in range(H):
            if (X>>v)&1:
                for w in range(H):
                    if (Y>>w)&1 and (XY>>((v+w)%H))&1:
                        high_count += (Z & shift(XZ,v) & shift(YZ,w)
                                      & shift(XYZ,v+w)).bit_count()
        result += low_count*high_count
    return result

B = H = 8
Q, N = 8*B, 8*B*H
sharp = [(1<<H)-1 if q%8 in (1,3,4,5,7) else 0 for q in range(Q)]
def direct(V):
    A = {(q+3*Q*v)%N for q,m in enumerate(V) for v in range(H) if (m>>v)&1}
    m = sum(1<<x for x in A)
    double = m | (m<<N)
    return sum((m & (double>>x) & (double>>y) & (double>>((x+y)%N))).bit_count()
               for x in A for y in A if (x+y)%N in A)
target = [0]*Q
for parity,required in ((1,21),(0,19)):
    groups = [(r,j,list(range(r+8*j,Q,24))) for r in range(parity,8,2) for j in range(3)]
    ids = next(ids for n in range(13) for ids in combinations(range(12),n)
               if sum(len(groups[i][2]) for i in ids)==required
               and (parity or all(0 not in groups[i][2] for i in ids)))
    for i in ids:
        for q in groups[i][2]:
            target[q]=(1<<H)-1
target[next(q for q in range(2,Q,2) if target[q]==0)] = 1
for name,V in (("sharp",sharp),("first area-target box union",target)):
    n = factor_count(B,H,V)
    assert n == direct(V)
    print(name,"odd/even areas",sum(m.bit_count() for m in V[1::2]),
          sum(m.bit_count() for m in V[::2]),"ordered cube count",n,flush=True)
for B,H in ((8,8),(16,4),(8,16),(16,8),(32,4),(16,16),(32,8),(64,4)):
    experiment(B,H)
```
