```python
from math import gcd, isqrt
from itertools import combinations
from collections import Counter
from hashlib import sha256

S=(0,1,3,8,46,51,53,54)
def mask(I):
    return sum(1<<i for i in I)
def norm(z):
    d=gcd(*(i-z[0] for i in z[1:]))
    v=tuple((i-z[0])//d for i in z)
    return min(v,tuple(v[-1]-i for i in v[::-1]))
def placements(v):
    for d in range(1,56//v[-1]+1):
        m=mask(d*i for i in v)
        for t in range(57-d*v[-1]):
            yield m<<t

# More explicit short-class witnesses: for each pair of coprime endpoint
# roots b,a <= 1024, test every intermediate index using exact square tests.
# Vectorize the preliminary residue filter only; isqrt decides every hit.
import numpy as np
W={}
limit=1024
mod=64*63*5*11
qr=np.zeros(mod,dtype=bool)
u=np.arange(mod,dtype=np.int64)
qr[u*u%mod]=True
for L in range(4,19):
    for a in range(1,limit+1):
        b=np.arange(a,dtype=np.int64)
        b=b[np.gcd(a,b)==1]
        if not len(b):
            continue
        z=L*(L*b*b+(a*a-b*b)*np.arange(1,L,dtype=np.int64)[:,None])
        pot=qr[z%mod]
        for j in np.flatnonzero(pot.sum(axis=0)>=3):
            mids=[int(i)+1 for i in np.flatnonzero(pot[:,j])
                  if isqrt(int(z[i,j]))**2==int(z[i,j])]
            for s in combinations(mids,3):
                v=(0,)+s+(L,)
                if gcd(*v)!=1:
                    continue
                key=norm(v)
                bb=int(b[j])
                start,step=L*L*bb*bb,L*(a*a-bb*bb)
                if v!=key:
                    start,step=start+L*step,-step
                if key not in W:
                    assert all(isqrt(start+step*i)**2==start+step*i for i in key)
                    W[key]=(start,step)
print("short normalized classes witnessed by endpoint roots <=1024:",len(W),flush=True)

old=[
(1,2,31,53,55),(1,11,12,23,24),(2,24,26,53,55),(3,22,25,51,54),
(1,3,13,53,54),(1,23,41,52,54),(1,2,12,53,55),(1,11,30,41,52),
(2,13,18,31,53),(2,13,18,41,53),(2,13,27,41,53),(2,13,31,41,53),
(2,13,18,48,53),(1,12,22,51,53),(1,22,35,40,53),(2,13,31,41,52),
(2,13,31,46,53),(2,27,38,41,53),(1,12,15,51,53),(1,12,17,30,51),
(2,18,27,31,51),(5,22,35,40,53),(2,27,31,48,53),(1,12,37,40,52),
(3,4,10,13)]
oldset=set()
for v in old:
    v=(0,)+v
    oldset.update(placements(v))
    oldset.update(placements(tuple(v[-1]-i for i in v[::-1])))

windows={}
for k,L in [(4,4)]+[(k,((3*k-(2 if k%2 else 1))**2-1)//24)
                      for k in range(5,12)]+[(12,54)]:
    for d in range(1,56//(k-1)+1):
        for t in range(57-(k-1)*d):
            w=mask(range(t,min(57,t+L*d),d))
            windows[w]=min(k-1,windows.get(w,99))

ids={}
quints=[]
for tail in combinations(range(1,19),4):
    if gcd(*tail)!=1:
        continue
    v=(0,)+tail
    k=norm(v)
    if k not in W:
        idx=ids.setdefault(k,len(ids))
        quints.extend((m,idx) for m in placements(v))
idkey=list(ids)
full=(1<<57)-1
totalhist=Counter()
records=[]
dig=[]
certified=[]
for shift in range(3):
    A=mask(i+shift for i in S)
    ban={}
    assert all(w&~A for w in oldset)
    for w in oldset:
        z=w&~A
        if z.bit_count()<=5:
            b=1<<(z.bit_length()-1)
            ban[z^b]=ban.get(z^b,0)|b
    unmet={}
    for w,idx in quints:
        z=w&~A
        unmet[z]=unmet.get(z,0)|(1<<idx)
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
    hist=Counter()
    best=[10**6,0,0]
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
            if left==1:
                H=A|h|b
                n=mis.bit_count()
                hist[n]+=1
                dig.append(H)
                if n<best[0]:
                    best[:]=[n,H,mis]
                if n==0:
                    certified.append(H)
                continue
            nxt=choices
            for s in new:
                nxt &= ~ban.get(s,0)
            cap2=[(c&~inc)|((cap[i+1]&inc) if i<4 else 0)
                  for i,c in enumerate(cap)]
            visit(h|b,left-1,nxt,subs+new,cap2,mis)
    visit(0,5,full&~A&~ban.get(0,0),(0,),cap,unmet.get(0,0))
    totalhist.update(hist)
    print("shift",shift,"tested survivors of specified filters",sum(hist.values()),
          "small end of missing-class histogram",sorted(hist.items())[:8],flush=True)
    if hist:
        n,h,m=best
        print("nearest mask",tuple(i for i in range(57) if h>>i&1),
              "unwitnessed short classes",[v for j,v in enumerate(idkey) if m>>j&1],flush=True)
print("distinct masks surviving specified filters",len(set(dig)),
      "digest",sha256(b''.join(h.to_bytes(8,'little') for h in sorted(set(dig)))).hexdigest())
print("distinct masks additionally surviving every sound historical short-class exclusion by witnesses:",
      len(set(certified)))
if certified:
    h=min(certified)
    I=tuple(i for i in range(57) if h>>i&1)
    print("example",I)
    print("local witnesses",{v:W[v] for v in sorted({norm(z) for z in combinations(I,5)}) if v[-1]<=18})
```
