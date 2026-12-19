```python
from itertools import combinations
from functools import reduce
from operator import and_, or_
from math import isqrt
from hashlib import sha256
import numpy as np

def bits(xs): return sum(1 << int(i) for i in xs)
def arr(xs,k): return np.array([bits(t) for t in combinations(xs,k)],dtype=np.uint64)
def pack(a): return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def pc(x):
    x=x-((x>>1)&np.uint64(0x5555555555555555))
    x=(x&np.uint64(0x3333333333333333))+((x>>2)&np.uint64(0x3333333333333333))
    return (((x+(x>>4))&np.uint64(0x0f0f0f0f0f0f0f0f))*np.uint64(0x0101010101010101))>>56
def placements(S):
    return {tuple(s+d*t for t in T) for d in range(1,56//S[-1]+1)
            for s in range(57-d*S[-1]) for T in (S,tuple(S[-1]-t for t in reversed(S)))}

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
for S in old:
    for T in placements(S):
        w=np.uint64(bits(T))
        M=M[(M&w)!=w]
M.sort()
assert sha256(M.astype("<u8",copy=False).tobytes()).hexdigest()=="455d66388d200bcc81f549f16c75c5e2bb8bcd3ec69e9db5a54ed915176f6c7a"
full=(1<<len(M))-1
at=[pack((M&np.uint64(1<<i))!=0) for i in range(57)]
rows=[
 ((0,2,13,18,31,53),(19,23)), ((0,2,13,18,41,53),(19,29,31)),
 ((0,2,13,27,41,53),(19,29,31)), ((0,2,13,31,41,53),(19,23)),
 ((0,2,13,18,48,53),(19,29,31)), ((0,1,12,22,51,53),(19,23)),
 ((0,1,22,35,40,53),(19,23,29)), ((0,2,13,18,31,52),(19,23)),
 ((0,2,13,31,46,53),(19,)), ((0,2,27,38,41,53),(23,29,31)),
 ((0,1,12,15,51,53),(23,29,31)), ((0,1,12,17,30,51),(19,23,31)),
 ((0,2,18,27,31,51),(19,)), ((0,5,22,35,40,53),(19,23,29)),
 ((0,2,27,31,48,53),(19,)), ((0,1,12,37,40,52),(19,23,29,31))]
robust_rows={6,13,14,15,16}
patterns,fail={},{}
for p in (19,23,29,31):
    R={z*z%p for z in range(p)}
    g=next(z for z in range(1,p) if z not in R)
    patterns[p]={(c,t):bits(i for i in range(57) if c*(i+t)%p in R)
                 for c in (1,g) for t in range(p)}
    fits=np.zeros(len(M),dtype=bool)
    for w in patterns[p].values(): fits|=(M&np.uint64(((1<<57)-1)^w))==0
    fail[p]=pack(~fits)

# Negative control: give all eleven non-robust shapes credit for every
# containing mask, even where no differential at a self-failing prime
# has been computed. Is there still a gain from the five robust shapes?
other_containment=all_covered=robust_covered=0
trials=[]
for k,(S,ps) in enumerate(rows,1):
    for T in sorted(placements(S)):
        c=reduce(and_,(at[i] for i in T))
        if k not in robust_rows: other_containment|=c
        for p in ps:
            covered=c&fail[p]
            all_covered|=covered
            if k in robust_rows:
                robust_covered|=covered
                if covered: trials.append((k,S,T,p,covered))
assert all_covered.bit_count()==28918 and robust_covered.bit_count()==21097
exclusive=robust_covered&~other_containment
print("distinct masks containing any non-robust shape; robust exclusions outside those:",
      other_containment.bit_count(),exclusive.bit_count())

# Labels on masks in the original pool, not a second pool. Distinguish
# purely combinatorial progress from masks already incompatible with the
# reported shorter-length results. A 13-hit window of length 54 is
# forbidden by Q(54)=12. A 52-window with 12 hits must be B or its reverse
# under the reported rigidity. All such windows here have index step one.
no54=np.ones(len(M),dtype=bool)
for s in range(4):
    w=np.uint64(((1<<54)-1)<<s)
    no54&=(M&w)!=M
rigid=np.ones(len(M),dtype=bool)
for s in range(6):
    w=np.uint64(((1<<52)-1)<<s)
    f=np.uint64(bits(s+i for i in B))
    r=np.uint64(bits(s+51-i for i in B))
    z=M&w
    rigid&=(pc(z)<12)|(z==f)|(z==r)
short=pack(no54&rigid)
exactspan=at[0]&at[56]
for name,g in (("span>=55",pack(no54)),("reported short conditions",short),
               ("span exactly 57",exactspan),("both short conditions and span 57",short&exactspan)):
    print(name,"pool / excluded / robust-excluded / robust outside other containment:",
          *[(a&g).bit_count() for a in (full,all_covered,robust_covered,exclusive)])

for label,g in (("strictest",short&exactspan&exclusive),("width 57 and short conditions",short&exactspan),
                ("width 57",exactspan),("outside other containment",exclusive)):
    available=[(k,S,T,p,c&g) for k,S,T,p,c in trials if c&g]
    if not available: continue
    # Prefer the directly placed row with the fully printed descent and
    # differential certificate. Then prefer fewer extra hits needed.
    choices=[]
    for k,S,T,p,c in available:
        j=(c&-c).bit_length()-1
        H=tuple(i for i in range(57) if int(M[j])>>i&1)
        possible={ct:w for ct,w in patterns[p].items() if bits(T)&~w==0}
        assert possible and all(bits(H)&~w for w in possible.values())
        extra=sorted(set(H)-set(T))
        blocker=next(a for n in range(1,len(extra)+1) for a in combinations(extra,n)
                     if all(bits(a)&~w for w in possible.values()))
        choices.append(((k!=6,S!=T,p!=19,len(blocker),H),k,S,T,p,H,possible,blocker))
    _,k,S,T,p,H,possible,blocker=min(choices,key=lambda a:a[0])
    c,t=next(iter(possible))
    zero=next((i for i in T if (t+i)%p==0),None)
    x=t if zero is None else -zero+c*p*p
    print("showcase stratum:",label,"row",k,"S",S,"placement",T,"p",p,"mask",H,
          "all (scalar,translate) for the placement",list(possible),"minimal extra blocker",blocker,
          "integral local witness (a,q)",(c*x,c),"six terms",tuple(c*(x+i) for i in T))
    break
```
