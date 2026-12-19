```python
from collections import Counter, defaultdict
from itertools import combinations
from functools import reduce
from operator import or_, and_
from math import gcd, isqrt
from fractions import Fraction as F
from hashlib import sha256
import numpy as np

def mask(I):
    return sum(1 << i for i in set(I))
def inds(m):
    return tuple(i for i in range(57) if int(m)>>i&1)
def digest(x):
    return sha256(np.sort(x).astype("<u8").tobytes()).hexdigest()
def counts(x):
    if hasattr(np,"bitwise_count"):
        return np.bitwise_count(x)
    x=x-((x>>1)&np.uint64(0x5555555555555555))
    x=(x&np.uint64(0x3333333333333333))+((x>>2)&np.uint64(0x3333333333333333))
    return (((x+(x>>4))&np.uint64(0x0f0f0f0f0f0f0f0f))*np.uint64(0x0101010101010101))>>56
def placements(S):
    D=max(S)
    return {mask(t+k*i for i in R) for k in range(1,56//D+1)
            for R in (S,[D-i for i in S]) for t in range(57-k*D)}
def anyof(x,ws):
    y=np.zeros(len(x),dtype=bool)
    for w in ws:
        w=np.uint64(w)
        y|=(x&w)==w
    return y
bench=(0,1,2,5,7,12,15,22,26,35,40,51)
other=sorted(set(range(57))-set(bench))
parts=[]
for k in (10,11,12):
    a=np.array([mask(S) for S in combinations(bench,k)],dtype="uint64")
    b=np.array([mask(S) for S in combinations(other,13-k)],dtype="uint64")
    parts.append((a[:,None]|b).ravel())
x=np.concatenate(parts)
for d in range(1,19):
    x=x[(x&(x>>d)&(x>>(2*d))&(x>>(3*d)))==0]
for n,L in enumerate((7,12,15,22,26,35,40,51),start=5):
    for d in range(1,56//(n-1)+1):
        for t in range(57-(n-1)*d):
            if t+(L-1)*d<=56 or t<d:
                w=np.uint64(mask(range(t,min(t+L*d,57),d)))
                x=x[counts(x&w)<n]
old=[(1,2,31,53,55),(1,11,12,23,24),(2,24,26,53,55),(3,22,25,51,54),
     (1,3,13,53,54),(1,23,41,52,54),(1,2,12,53,55),(1,11,30,41,52)]
P=x[~anyof(x,set.union(*(placements((0,*s)) for s in old)))]
assert digest(P)=="455d66388d200bcc81f549f16c75c5e2bb8bcd3ec69e9db5a54ed915176f6c7a"
rows=[
((2,13,18,31,53),(19,23)), ((2,13,18,41,53),(19,29,31)),
((2,13,27,41,53),(19,29,31)), ((2,13,31,41,53),(19,23)),
((2,13,18,48,53),(19,29,31)), ((1,12,22,51,53),(19,23)),
((1,22,35,40,53),(19,23,29)), ((2,13,18,31,52),(19,23)),
((2,13,31,46,53),(19,)), ((2,27,38,41,53),(23,29,31)),
((1,12,15,51,53),(23,29,31)), ((1,12,17,30,51),(19,23,31)),
((2,18,27,31,51),(19,)), ((5,22,35,40,53),(19,23,29)),
((2,27,31,48,53),(19,)), ((1,12,37,40,52),(19,23,29,31))]
bad={}
for p in (19,23,29,31):
    qr={j*j%p for j in range(1,p)}
    fits=np.zeros(len(P),dtype=bool)
    for t in range(p):
        for pos in (False,True):
            reject=mask(i for i in range(57) if (i+t)%p and (((i+t)%p in qr)!=pos))
            fits|=(P&np.uint64(reject))==0
    bad[p]=~fits
rm=np.zeros(len(P),dtype=bool)
for S,ps in rows:
    rm|=anyof(P,placements((0,*S))) & reduce(or_,(bad[p] for p in ps))
assert digest(P[rm])=="c4ff36dfc3d9da7efcff1ec9b2324023278e60427c3a77e61dd8b9b552712b44"
R=P[~rm]
print("corrected row 11 primes 23,29,31; reproduced prior/excluded/remaining:",
      len(P),int(rm.sum()),len(R),digest(R),flush=True)

pts=sorted((i+j,i*j,i,j) for j in range(57) for i in range(j+1))
lines={}
for k,(s,t,i,j) in enumerate(pts):
    groups=defaultdict(list)
    for z,w,l,r in pts[k+1:]:
        if z==s or i in (l,r) or j in (l,r):
            continue
        u,v=w-t,z-s
        g=gcd(u,v)
        groups[u//g,v//g].append((z,l,r))
    for (u,v),hs in groups.items():
        key=(u,v,v*t-u*s)
        if len(hs)>=3 and key not in lines:
            lines[key]=[(s,i,j)]+hs

def norm(S):
    s=sorted(S)
    g=reduce(gcd,(t-s[0] for t in s))
    r=tuple((t-s[0])//g for t in s)
    return min(r,tuple(r[-1]-t for t in reversed(r)))
def exc(I,u,v):
    z=[v*i-u for i in I if v*i!=u]
    return not z or all(z[0]*h>=0 and isqrt(z[0]*h)**2==z[0]*h for h in z)
def pack(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
allr=(1<<len(R))-1
bits=[pack((R&np.uint64(1<<i))!=0) for i in range(57)]
# A known point on the quartet's Jacobian: rank zero requires it to be torsion.
# At roots -ef,-eg,-fg, the point D=(0,efg) corresponds to infinity
# of the quartic y^2=x(x+e)(x+f)(x+g). Mazur bounds torsion order by 8
# in the presence of full rational 2-torsion.
def tors_order(S):
    _,e,f,g=S
    h=e*f+e*g+f*g
    a2=F(h); L=F(e*f*g)
    a4=L*(e+f+g)
    X,Y=F(0),L
    for k in range(2,9):
        if X==0:
            if Y==-L:
                return k
            m=a4/(2*L)
        else:
            m=(Y-L)/X
        X=m*m-a2-X
        Y=-L-m*X
    return 0
act=Counter()
patterns=defaultdict(int)
examples={}
five=defaultdict(int)
five_ex={}
allk=defaultdict(int)
for key,ps in lines.items():
    u,v,c=key
    data=[(s,i,j,allr if i==j else bits[i]&bits[j]) for s,i,j in ps]
    data=[t for t in data if t[-1]]
    for k in range(4,len(data)+1):
        any_active=False
        for ss in combinations(data,k):
            b=reduce(and_,(t[-1] for t in ss))
            if not b:
                continue
            any_active=True
            act[k]+=1
            allk[k]|=b
            S=norm(t[0] for t in ss)
            pairs=tuple((i,j) for s,i,j,_ in ss)
            I=sorted({h for i,j in pairs if i!=j for h in (i,j)})
            if exc(I,u,v):
                continue
            if k==4:
                patterns[S]|=b
                examples.setdefault(S,(key,pairs))
            elif k==5:
                five[S]|=b
                five_ex.setdefault(S,(key,pairs))
        if not any_active:
            break
print("active witnesses and distinct masks by number of simultaneous pair-products:",
      [(k,act[k],allk[k].bit_count()) for k in sorted(act)])
T=[(b.bit_count(),S,tors_order(S)) for S,b in patterns.items() if tors_order(S)]
print("active quartet shapes with exception ruled out:",len(patterns),
      "torsion D candidates:",len(T))
for n,S,o in sorted(T,reverse=True)[:45]:
    b=patterns[S]
    H=R[(b&-b).bit_length()-1]
    print("quartet",S,"order",o,"coverage",n,"line/pairs",examples[S],"sample",inds(H))
print("active quintet shapes, after exceptional-slope test:",len(five))
for S,b in sorted(five.items(),key=lambda z:-z[1].bit_count())[:30]:
    print("quintet",S,"coverage",b.bit_count(),"line/pairs",five_ex[S])
```
