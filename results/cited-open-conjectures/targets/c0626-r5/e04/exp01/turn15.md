```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter

# Use actual bucket slack, not a simultaneous lower bound of 48 on all
# nine heavy multiplicities. At q=8 at most one (E=2) or three (E=3)
# of the twelve types miss their bucket's upper eight-term packet.
# At higher q use multiples of these certified lower capacities.
# Active light types agree with the missing partner mod 4 (turns 12,13).
shapes = [(2,0,0),(1,1,0),(2,1,0),(1,1,1)]

@lru_cache(None)
def options(q,H):
    d = q//2
    flag = [(H>>1).bit_count()%2]+[(H>>j)&1 for j in range(1,5)]
    out = []
    for v in product(*[(-d,d) if s else (0,) for s in flag]):
        for t in (q,5*q):
            n = t-sum(v)
            if n>=0 and n%2==0 and n//2%q==d*(H&1):
                out.append((v,n//2,t))
    return sorted(out,key=lambda a:-a[2])

@lru_cache(None)
def witness(q,H,core,odd,lightmax):
    # odd=1,2,3 tests a heavy reverse column with all other reverse
    # corrections used evenly. odd=4 tests a light column after the
    # core is known to be canonical: heavy counts then have NO parity
    # restriction. lightmax is the maximum pooled count of the required
    # parity when selecting from the active light types independently.
    for v,B,t in options(q,H):
        lows,highs,steps = [],[],[]
        for i in range(5):
            if i==4:
                lo,hi = max(int(odd==4),-v[i]),min(lightmax,core[8]-v[i])
                step,par = 2,int(odd==4)
            else:
                lo,hi = max(0,-v[i]),min(core[2*i+1],core[2*i]-v[i])
                step = 2 if i and odd!=4 else 1
                par = int(i==odd)
            lo += (par-lo)%step
            hi -= (hi-par)%step
            if lo>hi:
                break
            lows.append(lo)
            highs.append(hi)
            steps.append(step)
        else:
            assert steps[0]==1 and highs[0]>lows[0]
            if sum(lows)<=B<=sum(highs):
                # Minkowski sum has no gaps: the first interval has two
                # consecutive integers and all later steps are 1 or 2.
                # Independently recover the five pairs and check the sum.
                R = [1]
                for a,b,s in zip(lows,highs,steps):
                    z = 0
                    for y in range(a,b+1,s):
                        z |= R[-1]<<y
                    R.append(z)
                assert R[-1]>>B&1
                bs = []
                for a,b,s,prev in reversed(list(zip(lows,highs,steps,R[:-1]))):
                    y = next(y for y in range(a,b+1,s) if y<=B and prev>>(B-y)&1)
                    bs.insert(0,y)
                    B -= y
                aa = [y+x for y,x in zip(bs,v)]
                assert sum(aa)+sum(bs)==t
                G = [sum(bs)]+[aa[i]-bs[i] for i in range(1,5)]
                assert all((x+q//2*((H>>j)&1))%q==0 for j,x in enumerate(G))
                return t
    return 0

for q in (8,16,32,64):
    for shape in shapes:
        E = sum(shape)
        slack = 16*E-23
        nd = slack//8
        report = Counter()
        bad = Counter()
        first = {}
        # Checking exactly nd demotions suffices by monotonicity.
        # Permuting the three complete transverse pairs preserves all
        # tests, as long as H and the selected column range over all.
        reps = Counter()
        for dem in combinations(range(12),nd):
            A = [7-int(i in dem) for i in range(9)]
            L = [2*v+1-int(i+9 in dem) if v else 0 for i,v in enumerate(shape)]
            pairs = sorted((A[i],A[i+1]) for i in (2,4,6))
            canon = tuple(A[:2])+sum((tuple(x) for x in pairs),())+(A[8],)
            reps[canon,tuple(sorted(L,reverse=True))] += 1
        for (c,l),weight in reps.items():
            core = tuple(v*(q//8) for v in c)
            light = tuple(v*(q//8) for v in l if v)
            ev = sum(a-a%2 for a in light)
            jobs = []
            if q>8:
                jobs += [('core',i,ev) for i in (1,2,3)]
            for j,a in enumerate(light):
                # Odd count from j and individually even counts elsewhere.
                cap = ev-(a-a%2)+(a-(a-1)%2)
                jobs.append(('light',4,cap))
            for stage,i,cap in jobs:
                for H in range(1,32):
                    t = witness(q,H,core,i,cap)
                    report[stage,t] += weight
                    if not t:
                        bad[stage,H] += weight
                        first.setdefault(stage,(core,light,i,H))
        print("q,light buckets, placements, outcomes (0=unresolved):",
              q,shape,sum(reps.values()),sorted(report.items()),
              "unresolved corrections:",sorted(bad.items()),
              "first unresolved:",first,flush=True)
```
