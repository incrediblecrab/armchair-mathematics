```python
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache

params = [(3,3),(4,3),(3,4),(7,3),(3,7),(4,4),(7,7),(4,7),(7,4)]
cases = {}

def register(k, r, indices, rows):
    for pq, i in zip(params, indices, strict=True):
        if i is not None:
            cases[*pq, k, r] = rows[i]

register(0,8,[0,1,1,1,1,2,3,1,1],[
    (273,44761,429427,434424),(315,54481,545067,573236),
    (303,51601,508203,525620),(299,50641,495915,509748)])
register(1,8,[0,1,1,1,1,2,3,1,1],[
    (723,118279,1142866,1169708),(777,130709,1289114,1343210),
    (765,127829,1252250,1295594),(761,126869,1239962,1279722)])
register(2,8,[0,1,1,1,1,2,3,1,1],[
    (1413,219187,2066147,2078644),(1486,235767,2260343,2308488),
    (1469,231687,2208119,2241032),(1465,230727,2195831,2225160)])
register(4,8,[0,1,2,1,1,3,4,1,2],[
    (5288,783209,7212292,7139817),(5396,807481,7492676,7467021),
    (5395,807241,7489604,7463053),(5379,803401,7440452,7399565),
    (5375,802441,7428164,7383693)])
register(0,9,[None,0,0,0,0,None,None,0,0],[
    (111,39947,737428,1786970,349270)])
register(1,9,[0,1,1,2,3,4,5,6,6],[
    (273,91883,1627548,3812636,722371),(416,146636,2665776,6358698,1221341),
    (414,145648,2642544,6290090,1205469),(415,146142,2654160,6324394,1213405),
    (303,105785,1913504,4550952,872819),(299,103837,1869836,4429680,846615),
    (418,147624,2689008,6427306,1237213)])
register(2,9,[0,1,1,2,2,3,4,5,5],[
    (697,214589,3636194,8243556,1520328),(894,291134,5099224,11841452,2224864),
    (890,289411,5061190,11733852,2200784),(767,244861,4245182,9795308,1833452),
    (757,240469,4150076,9535416,1777730),(899,293351,5148874,11983356,2256880)])
register(4,9,list(range(9)),[
    (3955,1166005,19246795,42653894,7694820),
    (4356,1326339,22377569,50488199,9252682),
    (4347,1321928,22276520,50199393,9188183),
    (4340,1319194,22217003,50028183,9148698),
    (4331,1316010,22153868,49862969,9113978),
    (4229,1278494,21484830,48350909,8848018),
    (4201,1267020,21243099,47700215,8709790),
    (4371,1333496,22543379,50973143,9364058),
    (4372,1332517,22509350,50858225,9335936)])

if "results" in globals():
    assert cases == {key:v[0] for key,v in results.items()}
assert len(cases) == 69 and len(set(cases.values())) == 40
cuts = {3: tuple(map(F,[-4,F(-1,2),F(-1,10),0])),
        4: tuple(map(F,[-16,-4,F(-1,3),F(-1,17),0]))}

def eval_num(g, x):
    a,b = x.as_integer_ratio()
    d = len(g)-1
    return sum(c*a**i*b**(d-i) for i,c in enumerate(g))

@lru_cache(None)
def gaps(g):
    points = cuts[len(g)-1]
    boxes = []
    for lo,hi in zip(points,points[1:]):
        left = eval_num(g,lo)
        assert left * eval_num(g,hi) < 0
        for _ in range(50):
            mid = (lo+hi)/2
            prod = left*eval_num(g,mid)
            if prod == 0:
                lo = hi = mid
                break
            if prod < 0:
                hi = mid
            else:
                lo = mid
        boxes.append((lo,hi))
    return [(v[0]-u[1],v[1]-u[0]) for u,v in zip(boxes,boxes[1:])]

def direction(old,new,i):
    if old == new:
        return "="
    a,b = gaps(old)[i]
    c,d = gaps(new)[i]
    assert d<a or b<c
    return "-" if d<a else "+"

def bounds(interval, scale=10**10):
    a,b = interval
    return (a*scale).__floor__(), (b*scale).__ceil__()

for r in (8,9):
    sub = {key:g for key,g in cases.items() if key[-1]==r}
    d = len(next(iter(sub.values())))-1
    print("RANK",r,"cuts",cuts[d],"minimum abs(den^degree G(cut))",
          [min(abs(eval_num(g,x)) for g in sub.values()) for x in cuts[d]])
    data = [(gap,key,i) for key,g in sub.items() for i,gap in enumerate(gaps(g))]
    winner = min(data)
    g = sub[winner[1]]
    i = winner[2]
    tied = [key for key,v in sub.items() if v==g]
    assert all(winner[0][1] < gap[0] for gap,key,j in data if key not in tied or j!=i)
    print("Smallest adjacent gamma gap: keys, index from left (1-based), bounds / 10^10",
          tied,i+1,bounds(winner[0]))
    stages = {"base -> one":[], "one -> symmetric two":[], "one -> unequal two":[],
              "base -> symmetric two":[]}
    for k in (0,1,2,4):
        for u in (4,7):
            for first in ((u,3),(3,u)):
                start = (3,3,k,r)
                mid = (*first,k,r)
                if start in sub:
                    stages["base -> one"].append((start,mid))
                for v in (4,7):
                    end = (*( (u,v) if first[0]==u else (v,u) ),k,r)
                    if end in sub:
                        stages["one -> "+("symmetric" if v==u else "unequal")+" two"].append((mid,end))
            if (3,3,k,r) in sub and (u,u,k,r) in sub:
                stages["base -> symmetric two"].append(((3,3,k,r),(u,u,k,r)))
    for stage,edges in stages.items():
        by_pattern = Counter("".join(direction(sub[a],sub[b],i) for i in range(d-1))
                             for a,b in edges)
        print(stage, "gap direction patterns left-to-right",dict(by_pattern))
```
