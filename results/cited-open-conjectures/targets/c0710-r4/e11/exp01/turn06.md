```python
from itertools import combinations
from functools import reduce
from operator import and_, or_
from math import isqrt
from hashlib import sha256
from sympy import primerange
import numpy as np

def bits(c): return sum(1 << int(i) for i in c)
def pack(a): return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def arr(c,k): return np.array([bits(t) for t in combinations(c,k)],dtype=np.uint64)
def pc(x):
    x=x-((x>>1)&np.uint64(0x5555555555555555))
    x=(x&np.uint64(0x3333333333333333))+((x>>2)&np.uint64(0x3333333333333333))
    return (((x+(x>>4))&np.uint64(0x0f0f0f0f0f0f0f0f))*np.uint64(0x0101010101010101))>>56
def placements(S):
    for d in range(1,56//S[-1]+1):
        for s in range(57-d*S[-1]):
            for T in (S,tuple(S[-1]-x for x in S[::-1])):
                yield tuple(s+d*x for x in T)

B=tuple(i for i in range(57) if isqrt(1+24*i)**2==1+24*i)
U=sorted(set(range(57))-set(B))
M=np.concatenate([(arr(B,k)[:,None]|arr(U,13-k)).ravel() for k in (10,11,12)])
for d in range(1,19):
    M=M[(M&(M>>d)&(M>>(2*d))&(M>>(3*d)))==0]
for k in range(12,4,-1):
    L=((3*k-(2 if k%2 else 1))**2-1)//24
    for d in range(1,56//(k-1)+1):
        for s in range(57-(k-1)*d):
            if s>=d and s+(L-1)*d>56: continue
            M=M[pc(M&np.uint64(bits(range(s,min(57,s+L*d),d))))<k]
old=[(0,1,2,31,53,55),(0,1,11,12,23,24),(0,2,24,26,53,55),(0,3,22,25,51,54),
     (0,1,3,13,53,54),(0,1,23,41,52,54),(0,1,2,12,53,55),(0,1,11,30,41,52)]
for T in set(t for S in old for t in placements(S)):
    w=np.uint64(bits(T))
    M=M[(M&w)!=w]
M.sort()
assert len(M)==64509 and np.all(M[1:]>M[:-1])
def digest(a): return sha256(a.astype("<u8",copy=False).tobytes()).hexdigest()
print("pool size, sorted LE-uint64 SHA256:",len(M),digest(M))

rows=[
 ((0,2,13,18,31,53),(19,23)),((0,2,13,18,41,53),(19,29,31)),
 ((0,2,13,27,41,53),(19,29,31)),((0,2,13,31,41,53),(19,23)),
 ((0,2,13,18,48,53),(19,29)),((0,1,12,22,51,53),(19,23)),
 ((0,1,22,35,40,53),(19,23,29)),((0,2,13,18,31,52),(19,)),
 ((0,2,13,31,46,53),(19,)),((0,2,27,38,41,53),(23,29,31)),
 ((0,1,12,15,51,53),(23,29,31)),((0,1,12,17,30,51),(19,23,31)),
 ((0,2,18,27,31,51),(19,)),((0,5,22,35,40,53),(19,23,29)),
 ((0,2,27,31,48,53),(19,)),((0,1,12,37,40,52),(19,23,29,31))]
assert sum(len(ps) for _,ps in rows)==37
P=(11,13,17,19,23,29,31)
def trans(T,p):
    R={z*z%p for z in range(p)}
    g=next(z for z in range(1,p) if z not in R)
    return [(c,t) for c in (1,g) for t in range(p) if all(c*(t+i)%p in R for i in T)]
fail={}
for p in P:
    fits=np.zeros(len(M),dtype=bool)
    R={z*z%p for z in range(p)}
    g=next(z for z in range(1,p) if z not in R)
    for c in (1,g):
        for t in range(p):
            no=bits(i for i in range(57) if c*(i+t)%p not in R)
            fits|=(M&np.uint64(no))==0
    fail[p]=pack(~fits)
at=[pack((M&np.uint64(1<<i))!=0) for i in range(57)]

# Stronger check on the SAME hypothesis: identify sextuples that admit
# an integral translate at every good odd prime, not just 11 through 31.
# The cover adjoining sqrt((t+i)/(t+S[0])) for the other five i is
# geometrically connected of degree 32, tamely branched at six points
# with inertia 2. Thus g=17, and at most 32 points are over infinity.
# For p>1300 Hasse-Weil gives p+1-34*sqrt(p)>32, hence a finite point.
# At a finite branch point the five nonzero entries still have one class.
assert (1300-31)**2>34**2*1300
bad=[[] for _ in rows]
for p in primerange(7,1301):
    R={j*j%p for j in range(p)}
    full=(1<<p)-1
    pos=bits(R)
    for k,(S,_) in enumerate(rows):
        if len({s%p for s in S})!=6: continue
        def rot(v,s):
            s%=p
            return ((v>>s)|(v<<(p-s)))&full
        if not any(reduce(and_,(rot(v,s) for s in S))
                   for v in (pos,(full^pos)|1)):
            bad[k].append(p)

covered=0
byprime={p:0 for p in P}
robust=0
tested_places=active_places=0
allcert=[]
for k,(S,ps) in enumerate(rows):
    for p in (7,)+P:
        assert len({i%p for i in S})!=6 or trans(S,p)
    per={p:0 for p in ps}
    witness=None
    places=set(placements(S))
    tested_places+=len(places)
    for T in sorted(places):
        c=reduce(and_,(at[i] for i in T))
        if not c: continue
        active_places+=1
        for p in ps:
            assert len({i%p for i in T})==6 and trans(T,p)
            b=c&fail[p]
            per[p]|=b
            if b and (witness is None or b.bit_count()>witness[0]):
                v=int(M[(b&-b).bit_length()-1])
                H=tuple(i for i in range(57) if v>>i&1)
                assert set(T)<=set(H) and not trans(H,p)
                witness=(b.bit_count(),T,p,H,trans(T,p))
    for p,b in per.items(): byprime[p]|=b
    union=reduce(or_,per.values(),0)
    allcert.append(union)
    new=(union&~covered).bit_count()
    covered|=union
    if not bad[k]: robust|=union
    print("row",k+1,"self-failing good primes (complete):",bad[k],
          "per prime",[(p,b.bit_count()) for p,b in per.items()],
          "union,new,cumulative:",union.bit_count(),new,covered.bit_count())
    if k==0 or not bad[k]:
        print("  example (placement score,T,p,full mask,all sextuple translates):",witness)
        if witness:
            _,T,p,H,ct=witness
            c,t=ct[0]
            z=next((i for i in T if (i+t)%p==0),None)
            x=t if z is None else -z+c*p*p
            a,q=c*x,c
            assert all((a+q*i)%p!=0 or a+q*i==(c*p)**2 for i in T)
            assert all(pow((a+q*i)%p,(p-1)//2,p) in (0,1) for i in T)
            print("  explicit p-adic integral six-hit witness (a,q), six terms:",
                  (a,q),tuple(a+q*i for i in T))
flags=np.unpackbits(np.frombuffer(covered.to_bytes((len(M)+7)//8,"little"),dtype=np.uint8),
                    bitorder="little")[:len(M)].astype(bool)
assert flags.sum()==covered.bit_count() and reduce(or_,byprime.values())==covered
print("distinct placements tested / with containment:",tested_places,active_places)
print("by-prime unions:",[(p,b.bit_count()) for p,b in byprime.items()])
print("all exclusions / remaining / SHA256 excluded / SHA256 remaining:",
      covered.bit_count(),len(M)-covered.bit_count(),digest(M[flags]),digest(M[~flags]))
print("curves passing the sextuple-only test at EVERY good prime; their deduplicated coverage:",
      [i+1 for i,b in enumerate(bad) if not b],robust.bit_count())
print("exclusive to individual rows:",
      [(i+1,(a&~reduce(or_,allcert[:i]+allcert[i+1:],0)).bit_count())
       for i,a in enumerate(allcert)])
```
