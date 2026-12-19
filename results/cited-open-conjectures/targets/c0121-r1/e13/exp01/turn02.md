```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb
from fractions import Fraction
from random import Random

# Every D selected in 17 or 57 independently permits F, and 07 permits F
# without D. Thus at total heights (A,B,C,D,E,f) the coefficient is
# C(D+d,f) times the f=0, d=0 coefficient. Along an F-row f stays fixed
# and D changes by one. Test the latter coefficient before this LC multiplier.
rng = Random(68043517)
Z = (0,)*5
tails = (
    (Z,(1,0,0,0,0),(1,1,0,0,0)),
    (Z,(0,0,1,0,0),(0,0,1,1,0)),
    (Z,(0,0,0,0,1),(1,0,0,0,1),(0,0,1,0,1),(1,0,1,0,1)),
)
@cache
def tailpoly(a,b,c):
    P = {Z:1}
    for terms,n in zip(tails,(a,b,c)):
        for _ in range(n):
            R = defaultdict(int)
            for x,w in P.items():
                for y in terms:
                    R[tuple(i+j for i,j in zip(x,y))] += w
            P = dict(R)
    return tuple(sorted(P.items()))

binom = [[comb(n,k) for k in range(n+1)] for n in range(520)]

def sampleheight(r,s,tail):
    B = rng.randint(2,r-2)
    C = rng.randint(1,B-1)
    D = rng.randint(2,s-2)
    A = rng.randint(1,D-1)
    T = rng.randint(1,B-C+D-A-1)
    E = C+A+T
    h,_ = rng.choice(tail)
    return tuple(i+j for i,j in zip((A,B,C,D,E),h))

def fullrow(r,s,tail,h):
    vals, peaks, modes = defaultdict(int), {}, {}
    for ti,(x,w) in enumerate(tail):
        A,B,C,D,E = (i-j for i,j in zip(h,x))
        U,V,T = B-C,D-A,E-C-A
        if not (0<=U<=r and 0<=V<=s):
            continue
        N = U+V
        lo,hi = max(-C,-A,T-N),min(r-B,s-D,T)
        if lo>hi:
            continue
        common = w*binom[r][U]*binom[s][V]
        bc,ba,bt,bu,bv = (binom[i] for i in (r-U,s-V,N,U,V))
        for k in range(lo,hi+1):
            t = T-k
            base = common*bc[C+k]*ba[A+k]
            vals[k] += base*bt[t]
            # Resolve the mode of the *unsummed* E split. z is E35-(C+k).
            z,rem = divmod((t+1)*(U+1),N+2)
            v = base*bu[z]*bv[t-z]
            if v>=peaks.get(k,0):
                m = {(ti,C+k+z)}
                if rem==0 and z>max(0,t-V):
                    m.add((ti,C+k+z-1))
                if v>peaks.get(k,0):
                    peaks[k],modes[k] = v,m
                else:
                    modes[k].update(m)
    return vals,modes

def exponent(p,h,k):
    r,s,a,b,c,d = p
    A,B,C,D,E = (i+k for i in h)
    return (-a+B-E,-r+E-A,-b+D-E,-s+E-C,-c+A-B+C-D,-d-D)

def check():
    overall, switched, compact = None,None,None
    totals = Counter()
    for r,s in ((8,13),(16,9),(15,32),(48,23),(32,64),(96,49),
                (63,128),(192,95),(127,256),(256,191),(256,33),(9,256)):
        stats = Counter()
        for a,b,c in ((1,1,0),(2,1,1),(1,2,2),(3,3,1)):
            tail = tailpoly(a,b,c)
            p = (r,s,a,b,c,0)
            seen = set()
            while len(seen)<24:
                h = sampleheight(r,s,tail)
                key = tuple(i-h[3] for i in h)
                if key in seen:
                    continue
                seen.add(key)
                vals,modes = fullrow(r,s,tail,h)
                lo,hi = min(vals),max(vals)
                stats["rows"] += 1
                if len(vals)!=hi-lo+1:
                    print("GAP",p,exponent(p,h,hi),[vals[k] for k in range(hi,lo-1,-1)])
                    return
                for k in range(lo+1,hi):
                    triple = (vals[k+1],vals[k],vals[k-1])
                    L,D,R = triple
                    n,d = D*D,L*R
                    exp = exponent(p,h,k)
                    if n<d:
                        print("FAIL",p,exp,triple)
                        return
                    stats["triples"] += 1
                    m1,m2,m3 = (modes[j] for j in (k+1,k,k-1))
                    change = m1.isdisjoint(m2) or m2.isdisjoint(m3)
                    ts = [{i for i,z in m} for m in (m1,m2,m3)]
                    tailchange = ts[0].isdisjoint(ts[1]) or ts[1].isdisjoint(ts[2])
                    stats["mode-switch triples"] += change
                    stats["tail-switch triples"] += tailchange
                    if overall is None or n*overall[1]<d*overall[0]:
                        overall = n,d,p,exp,triple
                    if change and (switched is None or n*switched[1]<d*switched[0]):
                        switched = n,d,p,exp,triple
                    if max(r,s)<=32 and tailchange and (compact is None or n*compact[1]<d*compact[0]):
                        modes3 = [sorted((tail[i][0],z) for i,z in m) for m in (m1,m2,m3)]
                        compact = n,d,p,exp,triple,modes3
        totals.update(stats)
        print((r,s),dict(stats),flush=True)
    print("TOTAL",dict(totals))
    for label,v in (("minimum",overall),("minimum with switch",switched),("small tail-switch witness",compact)):
        if v:
            n,d,p,e,tr = v[:5]
            print(label,"powers",p,"central Laurent exponent",e,"ratio",Fraction(n,d))
            print("consecutive coefficients",tr)
            if len(v)>5:
                print("maximizing (tail height, E35) for each coefficient",v[5])
check()
```
