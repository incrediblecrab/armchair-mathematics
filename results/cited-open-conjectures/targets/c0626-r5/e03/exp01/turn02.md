```python
from itertools import product, permutations
from collections import Counter
import numpy as np

syms = [tuple(sum(((i >> p[b]) & 1) << b for b in range(3)) ^ f
              for i in range(8)) for p in permutations(range(3)) for f in range(8)]
def canon(c):
    return min(tuple(c[i] for i in s) for s in syms)

def coarse():
    half = {}
    for h in product(range(8),repeat=4):
        L = sum(h)
        if L%8==0:
            half.setdefault((L,(h[1]+h[3])%8,(h[2]+h[3])%8),[]).append(h)
    ps = [p+r for (L,y,z),hs in half.items() for p in hs
          for r in half.get((24-L,-y%8,-z%8),())]
    ok = np.zeros((8,)*8,dtype=bool)
    ok[tuple(np.array(ps).T)] = True
    for ax in range(8):
        np.maximum.accumulate(ok,axis=ax,out=ok)
    tail = np.indices((8,)*6,dtype=np.int16).sum(0)
    return {canon((i,j,*map(int,r))) for i,j in product(range(8),repeat=2)
            for r in np.argwhere((8*(i+j+tail)+72>=383)&(~ok[i,j]))}

def cap(a,t):
    # At even j>0 any fiber with a>=max(5,j+2) realizes tag zero.
    return max(0,(a-2)//t) if a>=5 else 0

def covered(c,n):
    # c uses units of 64/n, so all individual selections have even size.
    f = min(range(4),key=lambda i:(c[i]+c[i^7],c[i]*c[i^7]))
    A,B = c[f],c[f^7]
    pairs = [(c[f^i],c[f^i^7]) for i in (1,2,4)]
    for u in range(A+1):
        for v in range(B+1):
            d = v-u
            opts = []
            for x,y in pairs:
                lst = []
                for h in (-1,0,1):
                    delta = d+n*h
                    lo,hi = max(0,-delta),min(y,x-delta)
                    if lo<=hi:
                        lst.append((h,lo,hi))
                opts.append(lst)
            for (i,l1,r1),(j,l2,r2),(k,l3,r3) in product(*opts):
                H=i+j+k
                if H%2==0:
                    continue
                Y=(3-H)*n//2+u-2*v
                if l1+l2+l3<=Y<=r1+r2+r3:
                    return True
    return False

boxes=coarse()
prev=8
print("grid 8 orbits",len(boxes))
for t in (4,2):
    vals = {i:[a for a in range(66) if cap(a,prev)==i] for i in range(64//prev)}
    top = {cap(a,t):a for a in range(66)}
    cand=set()
    for c in boxes:
        opts=[sorted({cap(a,t) for a in vals[i]}) for i in c]
        for e in product(*opts):
            if sum(top[i] for i in e)>=383:
                cand.add(e)
    rem={e for e in cand if not covered(e,64//t)}
    boxes={canon(e) for e in rem}
    print("grid",t,"tested children of representatives",len(cand),
          "remaining orbits",len(boxes),"by upper excess",
          sorted(Counter(sum(top[i] for i in e)-383 for e in boxes).items()))
    prev=t
print("grid 2 remaining upper corners (up to 32):")
for e in sorted(boxes)[:32]:
    print(tuple(top[i] for i in e))
```
