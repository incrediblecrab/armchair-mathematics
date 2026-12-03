```python
import itertools as it
import math
from collections import Counter
import numpy as np

reps = list(map(int, """
1064541 1064696 1067951 1067965 1072888 1126878 1127374 1128924 1129358 1129420
1152318 1153466 1259992 1260302 1260488 1285643 1285646 1289735 1292807 1292814
1522183 1522252 1522376 1559456 1657765 1657780 1669024 2113117 2113179 2113272
2113458 2116527 2116541 2118511 2118523 2121464 2127794 2143149 2144141 2144172
2238381 2242349 2242473 2275085 2275240 2504237 2504609 2536974 2537097 2537128
2537345 2608032 2610016 2717600 2781024 3720789 3720913 3721814 3721905 3721938
3754674 3822392 6900371 6900378 6900402 6900626 6901394 6902610 7915089 7916114
7948946 15288978 16793181 16793336 16796591 16796605 16801528 16905093 16905105
16905121 16905153 17014128 17014224 17014283 17014286 17018375 17021392 17021447
17021454 17034049 17250823 17288096 17397664 17429377 17927751 17927875 17931843
17943126 17943250 17953665 18074194 18876335 18876349 18877359 18877373 18879407
18879421 18890269 18890657 18890658 18890660 18890672 18891695 18891709 18904993
18904994 18904996 18905008 18923424 18937760 18956192 18970528 18990645 18990769
19002241 19021728 19036064 19044152 19063559 19063565 19063573 19063589 19063685
19092117 19092124 19092148 19092372 19121713 19124884 19129093 19321481 19354260
19383200 19429280 19551017 19974742 19974866 20006453 20006577 20105810 20107924
20112133 20137521 20140692 23155349 23155356 23155380 23155604 23184945 23188116
23192323 23380555 23380557 23380569 23380809 23382793 23417492 23421720 23612201
24134392 24134423 24141584 24665856
""".split()))
A = [(0,0,0),(0,1,1),(1,0,1),(1,1,0),(1,1,1)]
G = np.array([a+b for a in A for b in A],dtype=int)
perms = [(0,)+p+(4,) for p in it.permutations((1,2,3))]
def orbit(H):
    return {sum(1 << (5*(c[j] if tr else r[i]) + (r[i] if tr else c[j]))
                for i,j in map(lambda x: divmod(x,5),H))
            for r in perms for c in perms for tr in (0,1)}
pow4 = 4**np.arange(6)
spread2 = 2*np.array(list(it.product(range(2),repeat=6))) @ pow4
Dall = ((np.arange(2048)[:,None] >> np.arange(11)) & 1)
size = Dall.sum(axis=1)
axes = tuple(range(1,7))
hist = Counter()
full_ok = 0
ranges = []
seen = set()
for h in reps:
    H = [c for c in range(25) if h>>c&1]
    orb = orbit(H)
    assert len(H)==11 and not (seen & orb)
    seen.update(orb)
    weight = len(orb)
    C = np.zeros((34,)+(4,)*6,np.uint32)
    C[(0,)*7] = 1
    trace = [C.reshape(34,-1)] if h==reps[0] else None
    for g in G[H]:
        old = C
        C = old.copy()
        for d in (1,2,3):
            C[d:] += np.roll(old[:-d], tuple(d*g[::-1]), axis=axes)
        if trace is not None:
            trace.append(C.reshape(34,-1))
    C = C.reshape(34,4096)
    assert C.sum()==4**11 and C[24,0]==0
    S = Dall @ G[H]
    ids = np.flatnonzero((size%2==0)&np.all(S%2==0,axis=1))
    t = 24-size[ids]//2
    a = ((-S[ids]//2)%4) @ pow4
    counts = C[t[:,None],a[:,None]^spread2]
    lower = counts.min(axis=1)
    good = np.flatnonzero(lower>0)
    assert len(good)>0
    hist[int(size[ids[good]].min())] += weight
    ranges.append((len(good),int(lower.sum()),int(lower.max())))
    if np.any(np.all(C[t[good]]>0,axis=1)):
        full_ok += weight

    if trace is not None:
        j = min(good,key=lambda b:(size[ids[b]],ids[b]))
        D = Dall[ids[j]]
        marked = int(np.flatnonzero(D)[0])
        W = np.zeros((11,6),int)
        W[marked,0] = 1
        goal = (-S[ids[j]]//2 - 2*D@W)%4
        def profiles(n,s,r):
            if s<0 or s>3*n or not trace[n][s,int(r@pow4)]:
                return
            if n==0:
                yield ()
                return
            for y in range(4):
                for left in profiles(n-1,s-y,(r-y*G[H[n-1]])%4):
                    yield left+(y,)
        num = subtotal = 0
        for y in profiles(11,int(t[j]),goal):
            x = 2*D+4*np.array(y)
            exact = x @ (G[H]+4*W)
            assert x.sum()==96 and np.all(x<=15) and np.all(exact%16==0)
            binweight = math.prod(math.comb(15,int(v)) for v in x)
            if not num:
                print("Example H:",H,"seven lights:",[c for c in range(25) if c not in H][:7])
                print("D cells:",[H[i] for i in np.flatnonzero(D)],"t:",int(t[j]),
                      "F_t size:",int(np.count_nonzero(C[t[j]])),
                      "64 target profile counts min/max:",int(lower[j]),int(counts[j].max()))
                print("Shift only at cell",H[marked],"by 4e1; target for Y:",goal.tolist())
                print("First X on H:",x.tolist(),"integer lifted sum:",exact.tolist(),"indexed weight:",binweight)
            num += 1
            subtotal += binweight
        assert num==int(C[t[j],int(goal@pow4)])
        print("Exact #profiles and indexed subtotal for that D and twist:",num,subtotal)
assert len(seen)==7026 and len(reps)==173
print("Smallest universal D size -> labeled survivor H:",sorted(hist.items()))
print("Survivor H with a universal D in an entirely full layer:",full_ok)
print("Ranges (#universal D, sum over D of worst-target profile counts, best single-D guarantee):",
      [(min(c),max(c)) for c in zip(*ranges)])
print("Labeled placements (direct, rescued, total):",
      tuple(n*math.comb(14,7) for n in (math.comb(25,11)-7026,7026,math.comb(25,11))))
```
