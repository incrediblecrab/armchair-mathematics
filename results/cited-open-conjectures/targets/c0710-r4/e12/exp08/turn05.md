```python
from math import gcd, isqrt
from itertools import combinations
from collections import Counter
import numpy as np

S=(0,1,3,8,46,51,53,54)
def mask(I):
    return sum(1<<i for i in I)
def norm(I):
    d=gcd(*(i-I[0] for i in I[1:]))
    v=tuple((i-I[0])//d for i in I)
    return min(v,tuple(v[-1]-i for i in reversed(v)))
def places(v):
    for d in range(1,56//v[-1]+1):
        m=mask(i*d for i in v)
        for t in range(57-d*v[-1]):
            yield m<<t

# Witness bank, including both earlier searches.
W={}
def save(I,a,q):
    d=gcd(*(i-I[0] for i in I[1:]))
    v=tuple((i-I[0])//d for i in I)
    a,q=a+I[0]*q,d*q
    k=norm(I)
    if v!=k:
        a,q=a+v[-1]*q,-q
    if k not in W:
        assert q and all(isqrt(a+q*i)**2==a+q*i for i in k)
        W[k]=(a,q)

for q in range(1,1025):
    rows={}
    for x in range(9*q//4+6):
        rows.setdefault(x*x%q,[]).append(x*x)
    for row in rows.values():
        lo=0
        for hi,y in enumerate(row):
            while y-row[lo]>18*q:
                lo+=1
            if hi-lo>=4:
                for z in combinations(row[lo:hi],4):
                    save(z+(y,),0,1)

M=64*63*5*11
qr=np.zeros(M,dtype=bool)
s=np.arange(M,dtype=np.int64)
qr[s*s%M]=True
for L in range(4,19):
    j=np.arange(1,L,dtype=np.int64)[:,None]
    for a in range(1,1025):
        b=np.arange(a,dtype=np.int64)
        b=b[np.gcd(a,b)==1]
        z=L*(L*b*b+(a*a-b*b)*j)
        pot=qr[z%M]
        for c in np.flatnonzero(pot.sum(axis=0)>=3):
            mids=[int(i)+1 for i in np.flatnonzero(pot[:,c])
                  if isqrt(int(z[i,c]))**2==int(z[i,c])]
            for v in combinations(mids,3):
                bb=int(b[c])
                save((0,)+v+(L,),L*L*bb*bb,L*(a*a-bb*bb))
print("union of witnessed classes:",len(W),flush=True)

old=[
(1,2,31,53,55),(1,11,12,23,24),(2,24,26,53,55),(3,22,25,51,54),
(1,3,13,53,54),(1,23,41,52,54),(1,2,12,53,55),(1,11,30,41,52),
(2,13,18,31,53),(2,13,18,41,53),(2,13,27,41,53),(2,13,31,41,53),
(2,13,18,48,53),(1,12,22,51,53),(1,22,35,40,53),(2,13,18,31,52),
(2,13,31,46,53),(2,27,38,41,53),(1,12,15,51,53),(1,12,17,30,51),
(2,18,27,31,51),(5,22,35,40,53),(2,27,31,48,53),(1,12,37,40,52),
(3,4,10,13)]
oldset=set()
for v in old:
    v=(0,)+v
    oldset.update(places(v))
    oldset.update(places(tuple(v[-1]-i for i in reversed(v))))

windows={}
for k,L in [(4,4)]+[(k,((3*k-(2 if k%2 else 1))**2-1)//24)
                      for k in range(5,13)]+[(13,54)]:
    for d in range(1,56//(k-1)+1):
        for t in range(57-(k-1)*d):
            w=mask(range(t,min(57,t+L*d),d))
            windows[w]=min(k-1,windows.get(w,99))
I52=tuple(i for i in range(52) if isqrt(1+24*i)**2==1+24*i)
ties={mask(I52),mask(51-i for i in I52)}
def rigidity(h):
    for t in range(6):
        u=(h>>t)&((1<<52)-1)
        if u.bit_count()==12 and u not in ties:
            return False
    return True

ids={}
quints=[]
for tail in combinations(range(1,19),4):
    if gcd(*tail)!=1:
        continue
    v=(0,)+tail
    k=norm(v)
    if k not in W:
        n=ids.setdefault(k,len(ids))
        quints.extend((m,n) for m in places(v))
keys=list(ids)
counts=Counter()
needs=Counter()
examples={}
for shift in range(3):
    A=mask(i+shift for i in S)
    ban={}
    for w in oldset:
        z=w&~A
        assert z
        if z.bit_count()<=5:
            b=1<<(z.bit_length()-1)
            ban[z^b]=ban.get(z^b,0)|b
    unmet={}
    for w,i in quints:
        z=w&~A
        unmet[z]=unmet.get(z,0)|(1<<i)
    win={}
    for w,c in windows.items():
        c-=(w&A).bit_count()
        assert c>=0
        z=w&~A
        if c<min(5,z.bit_count()):
            win[z]=min(c,win.get(z,99))
    cap=[0]*5
    contains=[0]*57
    for j,(z,c) in enumerate(win.items()):
        bit=1<<j
        cap[c]|=bit
        while z:
            b=z&-z
            contains[b.bit_length()-1]|=bit
            z-=b

    def visit(h,left,choices,subs,cap,missing):
        while choices.bit_count()>=left:
            b=choices&-choices
            choices-=b
            inc=contains[b.bit_length()-1]
            if cap[0]&inc:
                continue
            new=tuple(s|b for s in subs)
            mis=missing
            for z in new:
                mis |= unmet.get(z,0)
            n=mis.bit_count()
            if n>2:
                continue
            if left==1:
                H=A|h|b
                if not rigidity(H):
                    continue
                counts[shift,n]+=1
                K=tuple(keys[j] for j in range(len(keys)) if mis>>j&1) if n else ()
                needs[K]+=1
                examples.setdefault(K,H)
                continue
            nxt=choices
            for s in new:
                nxt &= ~ban.get(s,0)
            cap2=[(c&~inc)|((cap[i+1]&inc) if i<4 else 0)
                  for i,c in enumerate(cap)]
            visit(h|b,left-1,nxt,subs+new,cap2,mis)
    visit(0,5,((1<<57)-1)&~A&~ban.get(0,0),(0,),cap,unmet.get(0,0))

print("after actual length cuts (12 allowed in 53/54), length-52 rigidity,"
      " all 24 old shapes and the named short exclusion:")
print("counts (shift, unwitnessed classes):",sorted(counts.items()))
print("one missing class, multiplicity:",[(k[0],n) for k,n in needs.most_common() if len(k)==1])
print("most frequent two-class profiles:",[(k,n) for k,n in needs.most_common() if len(k)==2][:15])
if () in examples:
    H=examples[()]
    I=tuple(i for i in range(57) if H>>i&1)
    K=sorted({norm(z) for z in combinations(I,5) if norm(z)[-1]<=18})
    print("fully witnessed example:",I,[(k,W[k]) for k in K])
```
