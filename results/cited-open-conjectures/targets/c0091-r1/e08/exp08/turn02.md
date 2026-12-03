```python
from pathlib import Path
src = r'''
import itertools as it
import pickle
from collections import Counter
import numpy as np
from ring3lab import PoleSAT,P,C4

def canon(a):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in a)

def swap(a):
    return tuple(a[i^1] for i in range(6))
def perm(a,p):
    return tuple(a[2*i+j] for i in p for j in (0,1))

def seamstates(test):
    edges=list(it.permutations(range(4),2))
    return sorted(a for w in it.product(edges,repeat=3)
                  if test(a:=sum(w,())))

class Domain:
    def __init__(self,S):
        self.S=S
        self.left=sorted({canon(s) for s in S})
        self.keys=sorted({canon(l+r) for l in self.left for r in S})
        self.index={a:i for i,a in enumerate(self.keys)}
    def table(self,sat):
        return sum(1<<i for i,a in enumerate(self.keys) if sat.solve(a[:6],a[6:]))
    def maps(self):
        maps=[]
        for rev in (0,1):
            for p,q in it.product(P,repeat=2):
                out=[]
                for a in self.keys:
                    l,r=a[:6],a[6:]
                    if rev: l,r=swap(r),swap(l)
                    out.append(self.index[canon(perm(l,p)+perm(r,q))])
                maps.append(out)
        return maps

def image(x,m):
    y=0
    while x:
        b=x&-x; x-=b
        y|=1<<m[b.bit_length()-1]
    return y

def minima(seq):
    m=[]
    for a in sorted(set(seq), key=lambda x:(x.bit_count(),x)):
        if not any((a&b)==b for b in m): m.append(a)
    return m
'''
Path('ring3dom.py').write_text(src)
from ring3dom import *
import time
t0=time.monotonic()
with open('ring3tiles.pkl','rb') as f: ts,mult=pickle.load(f)
D=Domain(seamstates(lambda a:len(set(a))==2))
T=[]
for t in ts:
    s=PoleSAT(t); T.append(D.table(s)); s.close()
with open('ring3core.pkl','wb') as f: pickle.dump((D.S,T),f)
print('states/orbits',len(D.S),len(D.keys),'seconds',round(time.monotonic()-t0,2))
for name in ['S0','S1','S2','H','M']:
    X=[a for t,a in zip(ts,T) if t[0][0]==name]
    print(name,'empty',X.count(0),'distinct',len(set(X)),'sizes',Counter(a.bit_count()//10*10 for a in X))
maps=D.maps()
orbits={x:{image(x,m) for m in maps} for x in set(T)}
U=set().union(*orbits.values())
mns=minima(U-{0})
print('oriented signatures',len(U),'nonempty minima',len(mns))
tr=[D.index[canon(a[6:]+a[:6])] for a in D.keys]
bad=[(i,j) for i,a in enumerate(mns) for j,b in enumerate(mns) if not(image(a,tr)&b)]
print('nonclosing ordered minimal pairs',len(bad),'/',len(mns)**2)
print('time',round(time.monotonic()-t0,2))
```
