```python
from itertools import product, permutations, combinations
from collections import defaultdict, Counter
import numpy as np

syms = [tuple(sum(((i >> p[b]) & 1) << b for b in range(3)) ^ f
              for i in range(8)) for p in permutations(range(3)) for f in range(8)]
half = defaultdict(list)
for h in product(range(8),repeat=4):
    if sum(h)%8 == 0:
        half[sum(h),(h[1]+h[3])%8,(h[2]+h[3])%8].append(h)
ps = [p+r for (L,y,z),hs in list(half.items()) for p in hs
      for r in half.get((24-L,-y%8,-z%8),())]
ok = np.zeros((8,)*8,dtype=bool)
ok[tuple(np.array(ps).T)] = True
for ax in range(8):
    np.maximum.accumulate(ok,axis=ax,out=ok)
tail = np.indices((8,)*6,dtype=np.int16).sum(0)
boxes = {min(tuple(c[i] for i in s) for s in syms)
         for i,j in product(range(8),repeat=2)
         for r in np.argwhere((8*(i+j+tail)+72>=383)&(~ok[i,j]))
         for c in [(i,j,*map(int,r))]}

# Pool small vertex f with neighbor f^i. Select u terms at f, 64-u
# at f^i, and none at their antipodes. At the two other neighbors use
# x_j=y_j-u, x_k=y_k-u; at their antipodes use y_j,y_k with
# y_j+y_k=64+u. Every such profile satisfies the quotient congruences.
# Both parities of y_j must be possible with all four padding
# selections interior. Use actual lower bounds, improving them by the
# total length constraint before testing.
def certify(c):
    hi = tuple(8*t+9 for t in c)
    lo = tuple(max(0,8*t+2 if t else 0,383-sum(hi)+hi[v])
               for v,t in enumerate(c))
    for f0 in range(4):
        good = True
        margin = 100
        for f in [f0,f0^7]:
            for i in (1,2,4):
                j,k = sorted({1,2,4}-{i})
                for u in range(hi[f]+1):
                    # 2<=x_j,x_k,y_j,y_k<=a-2
                    low = max(2+u,64+u-min(lo[f^k^7]-2,lo[f^k]-2+u))
                    high = min(lo[f^j^7]-2,lo[f^j]-2+u,64+u-(2+u))
                    margin = min(margin,high-low)
                    if high-low < 1:
                        good=False
                        break
        if good:
            return f0,margin
    return None

print("grid-8 boxes and antipodal-pool certificates (f,min interval width):")
for c in sorted(boxes):
    print(c,certify(c))

# With both padding parities, the four middle fibers give a subgroup
# H plus u*B, for constants H,B independent of u. Thus any 64-sum
# from the pool (shifting tags at f by B) completes. Pool size >=66
# always works, and if no pool reaches 66, the two small sizes sum
# to <=3 because the six pool sizes sum to 383+2*(a_f+a_antipode).
# Enumerate the resulting tightly constrained sizes up to the stabilizer.
fix = [s for s in syms if {s[0],s[7]}=={0,7}]
def comps(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for r in comps(n-i,k-1):
                yield (i,*r)
reps=set()
for b in range(4):
    for d in range(4-b):
        for short in comps(7+b+d,6):
            a=(b,*(65-x for x in short),d)
            if all(a[f]+a[f^i]<=65 for f in (0,7) for i in (1,2,4)):
                reps.add(min(tuple(a[i] for i in s) for s in fix))
print("pool-size survivors by small pair:",sorted(Counter((a[0],a[7]) for a in reps).items()))
print("central size range:",min(min(a[1:7]) for a in reps),max(max(a[1:7]) for a in reps))
```
