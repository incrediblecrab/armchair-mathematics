```python
# A missing trace forbids every cyclic interval realizing that trace, whether
# or not the trace is extreme. Use this to bound the total missing-rank weight
# required for a violation. Average over all images of the marked missing
# cell, not just images in which its support is a cyclic interval.
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb

V=511
def arc(i,k):
    return sum(1<<((i+j)%9) for j in range(k))
arcs=[arc(i,k) for k in range(1,9) for i in range(9)]
ix={a:i for i,a in enumerate(arcs)}
inc=[sum(1<<j for j,z in enumerate(arcs) if (a&z) not in (a,z)) for a in arcs]
wc=[comb(9,a.bit_count()) for a in arcs]
owner=[(1<<(j%9) if a.bit_count()==4 else
        1<<(ix[V^a]%9) if a.bit_count()==5 else 0) for j,a in enumerate(arcs)]
F=[]
def visit(rem,H,S,O):
    F.append((1134-S-21*(9-O.bit_count()),H,O))
    while rem:
        bit=rem&-rem; rem-=bit;j=bit.bit_length()-1
        visit(rem&inc[j],H|bit,S+wc[j],O|owner[j])
visit((1<<72)-1,0,0,0)
F.sort()
assert len(F)==136338 and F[0][0]==0

def rot(a,i):
    return ((a<<i)|(a>>(9-i)))&V
def rev(a):
    return sum(((a>>j)&1)<<(-j%9) for j in range(9))
def canonical(S,T):
    return min((rot(a,i),rot(b,i)) for a,b in ((S,T),(rev(S),rev(T))) for i in range(9))
def subs(x):
    y=x
    while True:
        yield y
        if not y:break
        y=(y-1)&x

# For S with a missing trace, every four-set containing S is unshattered.
# Whenever such a four-set occurs as a four-arc, its unowned indicator must
# be removed from U before upper-bounding b.
four=arcs[27:36]
bytype={}
for s in range(1,5):
    for k in range(s//2+1):
        orbs=Counter(canonical(x,t) for x in range(512) if x.bit_count()==s
                     for t in subs(x) if t.bit_count()==k)
        total=cnt=0
        for (x,t),mul in orbs.items():
            ban=sum(1<<j for j,a in enumerate(arcs) if (a&x)==t)
            forced=sum(1<<j for j,y in enumerate(four) if (x&y)==x)
            best=10**9
            for cost,H,O in F:
                if cost>=best:break
                if not H&ban:
                    best=min(best,cost+21*(forced&~O).bit_count())
            assert best<10**9
            total+=mul*best
            cnt+=mul
        assert cnt==comb(9,s)*comb(s,k)
        # 28 times the expected cost lower-bounds
        # 31752 - 252|H| - 42b. Complementation interchanges k and s-k.
        v=Fraction(28*total,cnt)
        bytype[s,k]=v
        print("missing cell (s,min(k,s-k))",(s,k),"dihedral orbits",len(orbs),
              "lower bound on 31752-252|H|-42b",v,flush=True)

# For an arbitrary missing four-set and any compatible pins, combine the
# one-cell bound with the independent pinned bound from turn 5. Find the
# minimum number m of missing four-sets that can possibly give score >=1.
# Even when smaller sets are missing, their counts are constrained by the
# normalized shadow inequalities and the pinned shattered four-set.
W=(252,224,189,144,84)
tot=[comb(9,j) for j in range(5)]
single=[min(v for (r,k),v in bytype.items() if r==s) for s in range(1,5)]
def allowed(m,pin):
    if m==0:return False
    # mj denotes the number of unshattered j-sets. The empty set is shattered.
    for m3 in range(tot[3]*m//tot[4]+1):
        for m2 in range(tot[2]*m3//tot[3]+1):
            for m1 in range(tot[1]*m2//tot[2]+1):
                M=[0,m1,m2,m3,m]
                if any(M[j]>tot[j]-comb(4,j) for j in range(1,5)):continue
                if any(M[j] and m<comb(9-j,4-j) for j in range(1,5)):continue
                bound=max([Fraction(pin)]+[single[j-1] for j in range(1,5) if M[j]])
                if sum(a*b for a,b in zip(W,M))>=bound+1:return True
    return False
pins={(1,2,0):4648,(1,2,1):4536,(1,3,0):1323,(1,3,1):1176,
      (1,4,0):168,(1,4,1):63,(2,2,0):6216,(2,2,1):6286,
      (2,3,0):2646,(2,3,1):2576,(2,3,2):2534,(2,4,1):1323,
      (2,4,2):1176,(3,2,0):9786,(3,2,1):10416,(3,3,1):6216,
      (3,3,2):6286,(3,4,2):4648,(3,4,3):4536}
print("necessary missing-four counts by remaining nonsingleton pin type:")
for key,p in pins.items():
    first=next((m for m in range(127) if allowed(m,p)),None)
    print(key,first)
```
