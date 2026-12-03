```python
from math import comb, lcm
from fractions import Fraction
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic
import numpy as np

# Extend the size-25 experiment. The relaxed score charges 42 rather than
# 84 on every shattered four-set, even if its unanchored mode is impossible.
# Search for any count vector whose resulting upper bound exceeds 31752.
# A split at a vertex of a shattered four-set must have a COMMON shattered
# triple in both children, including its three pairs and three singletons.
# Also, deleting any one coordinate is injective on an antichain. Apply
# Sauer to those projections, allowing rank-five faces when n>=32.
Q = 36
BUD = 252*Q-252-9*224
E = min(36,(BUD-1-4*144-42)//189)
U = min(84,(BUD-1-6*189-42)//144)
INF = 250
R = int.bit_count

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

@lru_cache(None)
def kk(n,r,step):
    v = 0
    for i in range(r,0,-1):
        if not n:
            break
        a = i
        while comb(a+1,i)<=n:
            a += 1
        n -= comb(a,i)
        v += C(a,i+step)
    return v

def budget(e,u,v):
    return 189*max(e,6)+144*max(u,4)+42*max(v,1)<BUD

def pareto(xs):
    ans = []
    best = [INF]*(U+1)
    for e,u,v in sorted(set(xs)):
        if best[u]>v:
            ans.append((e,u,v))
            for j in range(u,U+1):
                best[j] = min(best[j],v)
    return tuple(ans)

small = defaultdict(set)
for r in range(6):
    pts = range(1<<r)
    inc = [sum(1<<a for a in pts if a&b not in (a,b)) for b in pts]
    probes = [s for s in pts if 2<=R(s)<=4]
    def visit(P,B):
        if B:
            var = 0
            for b in B:
                var |= b^B[0]
            if var==(1<<r)-1:
                h = Counter(R(s) for s in probes if len({a&s for a in B})==1<<R(s))
                vec = (h[2],h[3],h[4])
                if budget(*vec):
                    small[r,len(B)].add(vec)
        while P:
            b = P&-P
            P ^= b
            a = b.bit_length()-1
            visit(P&inc[a],B+(a,))
    visit((1<<(1<<r))-1,())
tab = {key:pareto(vs) for key,vs in small.items()}

def counts(r,n):
    cap = min(Q,n) if r==9 else Q
    money = 252*cap-252-224*9
    weights = [Fraction(C(r,i)-C(r,i-1),C(r,i)) if i<=r//2 else Fraction(0)
               for i in range(5)]
    den = lcm(*(w.denominator for w in weights))
    w = [int(x*den) for x in weights]
    arr = []
    for e in range(min(E,C(r,2) if n>=4 else 0)+1):
        for u in range(min(U,C(r,3) if n>=8 else 0)+1):
            if kk(u,3,-1)>e:
                break
            for v in range(min(C(r,4) if n>=16 else 0,kk(u,3,1))+1):
                if 189*max(e,6)+144*max(u,4)+42*max(v,1)>=money:
                    break
                if r==9 and (not v or e<6 or u<4 or v>115):
                    continue
                # On r<=8 use the ballot inequality; on nine use the
                # reported nonnegative D9. No truncated Sauer assumption.
                if w[0]+w[1]*r+w[2]*e+w[3]*u+w[4]*v<den*n:
                    continue
                f5 = min(C(r,5),kk(v,4,1)) if n>=32 else 0
                # Sum Sauer over all r injective single-coordinate projections.
                if r*(1+r+e+u+v+f5-n)<r+2*e+3*u+4*v+5*f5:
                    continue
                arr.append((e,u,v))
    return np.array(arr,dtype=int).reshape((-1,3))

# A table at indices (e,u) stores a lower bound on h4. Insert all
# possible overlaps of chosen lower-envelope witnesses in ranks 2,3.
# The q4 table additionally designates the split point as lying in a
# shattered four-set. This table is only a necessary condition.
@lru_cache(maxsize=150000)
def insertions(a,c,d,q4):
    ae,au,av = a
    ce,cu,cv = c
    if q4:
        if d<3:
            return ()
        ae,ce,au,cu = max(3,ae),max(3,ce),max(1,au),max(1,cu)
    z = []
    v0 = av+cv-min(av,cv,C(d,4))
    for i in range(3 if q4 else 0,min(ae,ce,C(d,2))+1):
        e = d+ae+ce-i
        if e>E:
            continue
        for j in range(1 if q4 else 0,min(au,cu,C(d,3))+1):
            u,v = au+cu-j+i,v0+j
            if u<=U and budget(e,u,v):
                z.append((e,u,v))
    return tuple(z)

def lookup(raw,es,us,vs):
    if not raw:
        return np.zeros(len(es),dtype=bool)
    t = np.full((E+1,U+1),INF,dtype=np.int16)
    e,u,v = np.array(list(raw)).T
    np.minimum.at(t,(e,u),v)
    np.minimum.accumulate(t,axis=0,out=t)
    np.minimum.accumulate(t,axis=1,out=t)
    return t[es,us]<=vs

start = monotonic()
for r in (6,7,8,9):
    points = 0
    for n in (range(2,Q) if r<9 else range(25,Q+1)):
        if n>C(r,r//2):
            continue
        V = counts(r,n)
        if not len(V):
            if r==9:
                print("size",n,"excluded by count cuts",flush=True)
            continue
        es,us,vs = V.T
        anypass = np.zeros(len(V),dtype=bool)
        lo = np.full(len(V),r+1,dtype=int)
        hi = np.full(len(V),-1,dtype=int)
        lo4 = lo.copy()
        margin = []
        # Descending k: lo,hi,lo4 aggregate ALL allowable coordinate
        # splits having smaller side >=k. The designated minimum split
        # has smaller-child support contained in larger-child support.
        for k in range(n//2,0,-1):
            rawmin = set()
            min4 = set()
            for d in range(r):
                raw,qraw = set(),set()
                for x in range(d,r):
                    AA = tab.get((x,n-k),())
                    if not AA:
                        continue
                    for y in range(d,r-x+d):
                        CC = tab.get((y,k),())
                        if not CC:
                            continue
                        for a in AA:
                            for c in CC:
                                z = insertions(a,c,d,False)
                                raw.update(z)
                                if y==d:
                                    rawmin.update(z)
                                if d>=3:
                                    z4 = insertions(a,c,d,True)
                                    qraw.update(z4)
                                    if y==d:
                                        min4.update(z4)
                ok = lookup(raw,es,us,vs)
                lo[ok] = np.minimum(lo[ok],d)
                hi[ok] = np.maximum(hi[ok],d)
                if qraw:
                    ok4 = lookup(qraw,es,us,vs)
                    lo4[ok4] = np.minimum(lo4[ok4],d)
            ok = lookup(rawmin,es,us,vs)
            ok &= (r*lo<=2*es)&(r*hi>=2*es)
            ok &= (vs==0)|((lo4<r)&(4*lo4+(r-4)*lo<=2*es))
            anypass |= ok
            if r==9 and np.any(ok):
                margin.append((k,int(ok.sum())))
        survivors = [tuple(map(int,v)) for v in V[anypass]]
        tab[r,n] = pareto(survivors)
        points += len(tab[r,n])
        if r==9:
            print("size",n,"initial/remaining count vectors",len(V),len(survivors),
                  "open minimum-column sizes/counts",margin,
                  "lower envelope",tab[r,n][:12],flush=True)
    print("dimension",r,"slice envelope points",points,"elapsed",round(monotonic()-start,1),
          flush=True)
```
