```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
import numpy as np

# Resolve the standalone singleton profiles too, including budgets ruled out
# by planar capacity. They have 34 projected heights, two holes, and E<=27,
# hence need M>=8 missing directions. The completion argument applies already
# at M>=7 (degree of the numerator <=3 for two holes). Seven power sums
# therefore suffice. Enumerate all support sizes at once by meet-in-the-middle.
p=37
F=frozenset(range(1,37))
J=7
shifts=np.arange(J,dtype=np.uint64)*6
def half(lo):
    v=np.zeros((1,J),np.uint8)
    for x in range(lo,lo+18):
        w=np.array([pow(x,j,p) for j in range(1,J+1)],np.uint8)
        v=np.vstack((v,(v+w)%37))
    return v
def pack(a):
    return np.bitwise_or.reduce(a.astype(np.uint64)<<shifts,axis=1)
left,right=half(1),half(19)
R=pack(right)
order=R.argsort()
keys=R[order]
def recover(u):
    return frozenset(i+1 for i in range(36) if u>>i&1)
def scale(s,t):
    return frozenset(x*t%37 for x in s)
def missing(A,B,C):
    return tuple(t for t in range(1,36)
                 if len(A|scale(B,t)|scale(C,-1-t))==len(A)+len(B)+len(C))
allowed={}
for mu in (0,1):
    target=np.array([mu]+[0]*6,np.uint8)
    key=pack((37+target-left)%37)
    starts,ends=np.searchsorted(keys,key,'left'),np.searchsorted(keys,key,'right')
    vals=defaultdict(set)
    for i in np.flatnonzero(starts<ends):
        for j in order[starts[i]:ends[i]]:
            s=recover(int(i)|(int(j)<<18))
            assert all(sum(pow(x,d,p) for x in s)%37==(mu if d==1 else 0)
                       for d in range(1,J+1))
            if 7<=len(s)<=22: vals[len(s)].add(s)
    allowed[mu]=vals
    print("mu",mu,"support counts",dict(sorted((n,len(c)) for n,c in vals.items())))

hist=Counter()
completed={}
for mu,S in allowed.items():
    for a in range(7,13):
        for b in range(a,(36-a)//2+1):
            c=36-a-b
            for A,B in product(S[a],S[b]):
                Cs=set()
                for t in range(1,36):
                    tB=scale(B,t)
                    if A.isdisjoint(tB):
                        C=scale(F-(A|tB),pow(-1-t,-1,37))
                        assert len(C)==c and C in S[c]
                        Cs.add(C)
                for C in Cs:
                    miss=missing(A,B,C)
                    hist[(a,b,c),len(miss)]+=1
                    if len(miss)>=8 and len(miss)>completed.get((a,b,c),(0,))[0]:
                        completed[(a,b,c)]=len(miss),(A,B,C),miss
print("completion histogram, by sorted sizes and # missing:", sorted(hist.items()))
print("completion maxima >=8:",[(n,r[0]) for n,r in sorted(completed.items())])

def budgetgen(k=3):
    for a in range(k,13):
        for b in range(a,(36-a)//2+1):
            for c in range(b,37-a-b):
                yield (a,b,c)
@cache
def K(x,y):
    return min(q*((x+q-1)//q+(y+q-1)//q-1) for q in (1,2,3,4,6,9,12,18,36))
raw=Counter(); yes=Counter()
att=defaultdict(set)
for D in budgetgen():
    E=36-sum(D)
    for x in range(1,33):
        for y in range(1,34-x):
            n=(x,y,34-x-y)
            if any(D[i]==D[j] and n[i]>n[j] for i,j in combinations(range(3),2)):continue
            if max(K(n[i],n[j])-1 for i,j in combinations(range(3),2))>E:continue
            raw[D]+=1
            ns=tuple(sorted(n))
            # Sort before matching: any permutation of the normalized rays
            # is induced by a linear map, and deleting heights preserves
            # every formerly missing direction. Conversely a completion
            # exists preserving ALL missing directions of any solution.
            best=max((r[0] for s,r in completed.items() if all(i<=j for i,j in zip(ns,s))),default=0)
            if best>=35-E:
                yes[D]+=1;att[D].add((ns,35-best))
print("standalone k=3 singleton profile records raw",sum(raw.values()),
      "with actual heights",sum(yes.values()),"budgets",dict(sorted(yes.items())))
for d,options in sorted(att.items()):
    print("d",d,"sorted populations and exact minima external:",sorted(options))

# For every other k=3 profile with one of the four remaining budgets,
# bound the first layer and test whether the same completion method can
# reduce it to one of the exactly enumerated supports above.
@cache
def shapes(n,b,hi):
    if n==0:return ((),)
    if not b:return ()
    return tuple((x,)+s for x in range((n+b-1)//b,min(hi,n)+1) for s in shapes(n-x,b-1,x))
for D in ((3,3,3),(3,3,4),(3,3,5),(3,4,4)):
    E=36-sum(D); counts=Counter(); ex={}
    for x in range(1,33):
        for y in range(1,34-x):
            n=(x,y,34-x-y)
            if any(D[i]==D[j] and n[i]>n[j] for i,j in combinations(range(3),2)):continue
            for h in product(*(shapes(a,b-2,a) for a,b in zip(n,D))):
                if all(len(v)==1 for v in h):continue
                if any(D[i]==D[j] and n[i]==n[j] and h[i]>h[j] for i,j in combinations(range(3),2)):continue
                lo=[0]*5
                for i,j in combinations(range(3),2):
                    for s,a in enumerate(h[i]):
                        for t,b in enumerate(h[j]):
                            for m in range(1,s+t+2):
                                lo[m-1]=max(lo[m-1],K(a,b)-int(D[3-i-j]>=m))
                if sum(lo)>E:continue
                ns=tuple(sorted(v[0] for v in h));holes=36-sum(ns)
                M=35-(E-sum(lo[1:]))
                if M>=max(8,3*holes+1):
                    best=max((r[0] for ss,r in completed.items() if all(i<=j for i,j in zip(ns,ss))),default=0)
                    status="ruled out" if best<M else "first layer possible"
                else: status="completion hypothesis not met"
                counts[status]+=1;ex.setdefault(status,(h,M,holes,lo))
    print("multi",D,dict(counts),"examples",ex)
```
