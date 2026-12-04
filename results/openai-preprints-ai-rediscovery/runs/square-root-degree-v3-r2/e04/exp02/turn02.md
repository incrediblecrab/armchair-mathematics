```python
from collections import Counter, defaultdict
from itertools import combinations
from fractions import Fraction as Q
import pickle
import sympy as sp

class PlainData(pickle.Unpickler):
    def find_class(self, module, name):
        raise ValueError("unexpected non-data record")

with open("/tmp/five-cubic-delay-ba5jchl4/profiles.pkl","rb") as f:
    reps,pending=PlainData(f).load()
p=sp.symbols('p')
rootstats=Counter()
proofs=Counter()
hard=[]
strict=[]
def mixtures(k,d):
    if k==1:
        yield (d,)
    else:
        for i in range(d+1):
            for rem in mixtures(k-1,d-i):
                yield (i,)+rem
def certificate(H,v):
    I=[i for i in range(5) if v[i]]
    if sum(abs(v[i]) for i in I)<=1:
        return "box", None
    for d in (1,2,3,4,5,6,7,8,10,12,16,24):
        for ns in mixtures(len(H),d):
            w=[sum(n for n,s in zip(ns,H) if s>>i&1) for i in I]
            if min(w)>0 and sum(d*v[i]**2/m for i,m in zip(I,w))<=1:
                return f"dual/{d}",ns
    return None,None
for t,H,a,g in pending:
    F=sp.Poly(sum(c*p**j for j,c in enumerate(a)),p)
    roots=list(dict.fromkeys(r for r in F.real_roots() if 0<r<1))
    for root in roots:
        rootstats[str(root)]+=1
        if not root.is_Rational:
            hard.append((hex(t),H,a,str(root),g))
            continue
        r=Q(int(root.p),int(root.q))
        v=[u+b*r+c*r*r for u,b,c in g]
        kind,ns=certificate(H,v)
        if kind is not None:
            proofs[kind]+=1
        else:
            hard.append((hex(t),H,a,str(root),tuple(map(str,v))))
print("gates",len(pending),"roots",sorted(rootstats.items()),"certificates",sorted(proofs.items()))
print("uncertified",len(hard))
for z in hard: print(z)
```
