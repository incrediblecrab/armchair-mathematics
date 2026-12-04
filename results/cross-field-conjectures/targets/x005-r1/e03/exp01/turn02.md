```python
from pathlib import Path
import sys, time
from collections import Counter
work = Path("/tmp/four_color_profiles_l4k5g61b")
sys.path.insert(0, str(work))
from experiment import *

# Between two colored occurrences, the unrestricted winning set of any
# uncolored vertex is a positive union/intersection formula in the entry
# sets of the remaining colored vertices and the sink. Enumerate profiles
# on the eight colored vertices first, without fixing any uncolored edges.
source2 = r'''
from experiment import *

def words4():
    def rec(xs, used):
        if len(xs)==8:
            yield (0,*xs,0)
        else:
            for j in range(min(len(used)+1,4)):
                if j==len(used):
                    yield from rec(xs+[1<<j],used+[1])
                elif used[j]<2:
                    u=used.copy()
                    u[j]+=1
                    yield from rec(xs+[1<<j],u)
    yield from rec([],[])

def skeletons(c):
    D = domains(c)
    end = D[-1] & 32767
    def rec(v,W,T):
        if not v:
            yield (1,)+W
            return
        vals = choices(tuple(sorted({x & D[v] for x in T})))[0]
        for a in vals:
            yield from rec(v-1,(a,)+W,(pull(a,c[v],4),)+T)
    yield from rec(len(c)-2,(end,),(pull(end,c[-1],4),))

@lru_cache(None)
def maxhs(a):
    return tuple(h for h in bits(a) if not any(j!=h and (h & j)==h for j in bits(a)))

def gapvals(c,W):
    T = [pull(a,b,4) for a,b in zip(W,c)]
    p=0
    vals=[]
    for v in range(len(c)-1):
        p |= c[v]
        d=domain(p,0)
        vals.append(choices(tuple(sorted({t & d for t in T[v+1:]})))[0])
    return vals
'''
(work/"skeleton.py").write_text(source2)
from skeleton import *

t0=time.monotonic()
counts=[]
for c in words4():
    n=sum(1 for _ in skeletons(c))
    counts.append((n,c))
print("skeletons by word: total, min, median, max, distinct counts:",
      sum(x for x,c in counts),min(counts),sorted(counts)[52],max(counts),
      len(set(x for x,c in counts)))
print("ten most numerous:",sorted(counts,reverse=True)[:10])
print("census elapsed",round(time.monotonic()-t0,2))

# Also measure the size of the complete uncolored-profile alphabet at every
# cut, rather than only sampling the four uncolored profiles in the seed.
rng=Random(882371)
stats=Counter()
largest=None
for n,c in counts:
    take=set(rng.sample(range(n),min(n,80)))
    for i,W in enumerate(skeletons(c)):
        if i not in take: continue
        vals=gapvals(c,W)
        nodes=sum(len(set(z)-{0}) for z in vals)
        width=max(len(maxhs(a)) for z in vals for a in z)
        stats[width]+=1
        data=(nodes,c,W,[len(z) for z in vals])
        if largest is None or nodes>largest[0]: largest=data
print("sampled skeletons by largest number of maximal masks in a gap profile:",sorted(stats.items()))
print("largest sampled all-gap alphabet (nodes, order, skeleton W, gap sizes):",largest)
print("elapsed",round(time.monotonic()-t0,2))
```
