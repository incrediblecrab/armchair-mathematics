```python
from pathlib import Path
import tempfile, sys
work = Path(tempfile.mkdtemp(prefix="tprop1_bridge_"))
module = r'''
from itertools import product
from functools import lru_cache

A = [(s*x,s*y,s,s) for s in (1,-1) for x,y in product((0,1,2,5),repeat=2)]
Z = (0,)*6

def le6(u,v):
    return (u[0]<=v[0] and u[1]<=v[1] and u[2]<=v[2] and
            u[3]<=v[3] and u[4]<=v[4] and u[5]<=v[5])

def mini(S,le):
    out=[]
    for v in sorted(set(S)):
        if not any(le(u,v) for u in out):
            out.append(v)
    return tuple(out)

def pair(d,q,x,mine):
    delta=x*(1-4*mine)
    return d+delta,min(q+delta,d+delta-4*max(0,-x if mine else x))

def step6(S,c):
    x,y,s,_=c
    out=[]
    for d,q,f,z,p,b in S:
        for i in range(3):
            nd,nq=pair(d,q,x,i==0)
            nf,nz=pair(f,z,y,i==1)
            lo,hi=p+s,b+s
            if i==2:
                if s>0: hi-=4*s
                else: lo-=4*s
                lo,hi=sorted((lo,hi))
            if nq<=0 and nz<=0 and hi<=4:
                out.append((nd,nq,nf,nz,lo,hi))
    return mini(out,le6)

def covers6(S,T):
    return all(any(le6(u,v) for u in S) for v in T)

def refs():
    words=[()]
    states=[(Z,)]
    for w,T in zip(words,states):
        for j,c in enumerate(A):
            S=step6(T,c)
            assert S
            if not any(covers6(S,U) for U in states):
                words.append(w+(j,))
                states.append(S)
                assert len(words)<2000
    return words,states

def le8(u,v):
    return all(x<=y for x,y in zip(u,v))

def step8(S,c):
    out=[]
    for a in range(4):
        for u in S:
            v=tuple(z for i,x in enumerate(c) for z in pair(u[2*i],u[2*i+1],x,i==a))
            if max(v[1::2])<=0:
                out.append(v)
    return mini(out,le8)

@lru_cache(None)
def labeled(w):
    if not w: return ((0,)*8,)
    return step8(labeled(w[:-1]),A[w[-1]])

def uniform(S,signs):
    for rec in product(range(4),repeat=len(signs)):
        weight=[sum((3 if s<0 else 1) for s,a in zip(signs,rec)
                    if (s<0)==(a==i)) for i in range(4)]
        if max(weight)>4: continue
        if any(all(4*u[2*i+1]+weight[i]*(u[2*i]-u[2*i+1])<=0
                   for i in range(4)) for u in S):
            return True
    return False
'''
(work/'bridge.py').write_text(module)
sys.path.insert(0,str(work))
import bridge as B
from collections import Counter
import pickle
W,S=B.refs()
F=[B.labeled(w) for w in W]
hard={l:[j for j,T in enumerate(F) if not B.uniform(T,(-1,)*l)] for l in (3,4)}
with (work/'references.pkl').open('wb') as f:
    pickle.dump((W,S,F,hard),f)
print('work',work)
print('references',len(W),'depths',sorted(Counter(map(len,W)).items()),'labeled states',sum(map(len,F)))
print('no uniform map for three chores:',hard[3])
print('no uniform map for four chores:',len(hard[4]),'first indices',hard[4][:20])
print('sample reference IDs and words',[(i,W[i]) for i in hard[3][:10]])
```
