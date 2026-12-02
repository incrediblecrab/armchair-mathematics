```python
from pathlib import Path
src = '''
import numpy as np
from itertools import product
from functools import lru_cache

@lru_cache(None)
def base(k):
    V=np.array([i for i in range(1<<k) if not i&(i>>1)&(i>>2)],dtype=np.int32)
    U=np.repeat(np.arange(4,dtype=np.int32),len(V))
    V=np.tile(V,4)
    ids=np.full(4<<k,-1,np.int32)
    ids[(U<<k)+V]=np.arange(len(U))
    out=[]
    for a,b in product(range(2),repeat=2):
        X=2*U+a
        Y=2*V+b
        P=np.flatnonzero(((X&7)!=7)&((Y&7)!=7)).astype(np.int32)
        Q=ids[((X[P]&3)<<k)+(Y[P]&((1<<k)-1))]
        out.append((P,Q,X[P],Y[P],a,b))
    return len(V),out

def test(f,pin,steps=70):
    ds=[(d,j if pin=='H' else -j-d)
        for d in (1,2) for j in range(len(f)-d) if f[j]==f[j+d]=='1']
    if not ds:return False
    top=max(v for d,v in ds)
    k=max(2,max(top-v+d for d,v in ds))
    n,edges=base(k)
    P=[];Q=[];C=[]
    for p,q,x,y,a,b in edges:
        ok=np.ones(len(p),dtype=bool)
        if a:
            for d,t in ds:
                r=top-t
                ok &= ((x & (1<<d))==0)|((y & (1<<r))==0)|((y & (1<<(r+d)))==0)
        P.append(p[ok]);Q.append(q[ok])
        C.append(np.full(ok.sum(),16*a+8*b-15 if pin=='H' else 4*a+4*b-5,np.int32))
    P,Q,C=map(np.concatenate,(P,Q,C))
    z=np.zeros(n,np.int32)
    for it in range(steps):
        zz=z.copy()
        np.maximum.at(zz,Q,z[P]+C)
        if np.array_equal(zz,z):
            assert np.all(z[Q]>=z[P]+C)
            return True
        z=zz
    return False

def covered(f,rules):
    n=len(f); x=int(f,2)
    return any(len(t)<=n and any((x>>i)&tmask==tmask for i in range(n-len(t)+1))
               for t,tmask in rules)

def count(m,h,rules):
    # Anchor a zero at the cut. Enforce every forbidden word across the cut
    # by counting closed walks, using the prefix automaton for literal words.
    from collections import defaultdict
    pats={'111'}
    for t,_ in rules:
        for i in range(1<<t.count('0')):
            k=0; w=''
            for c in t:
                if c=='1': w+='1'
                else: w+=str((i>>k)&1);k+=1
            if '111' not in w:pats.add(w)
    pref={''}|{w[:i] for w in pats for i in range(1,len(w))}
    go={}
    for s in pref:
        for b in (0,1):
            u=s+str(b)
            if any(u.endswith(t) for t in pats):continue
            while u not in pref:u=u[1:]
            go[s,b]=u
    # No cyclic-word enumeration: coefficient of a trace of a transfer matrix.
    # A 3-step block can hold at most 2 ones, so prune by remaining capacity.
    ans=0
    for start in pref:
        v={(start,0):1}
        for i in range(m):
            nv=defaultdict(int)
            low=h-(2*(m-i-1)+2)//3
            for (s,j),muls in v.items():
                for b in (0,1):
                    q=go.get((s,b))
                    if q is not None and low<=j+b<=h:nv[q,j+b]+=muls
            v=nv
        ans+=v.get((start,h),0)
    return ans
'''
Path('rowcert.py').write_text(src)
from rowcert import test,covered,count
rules={}
for side in ('H','S'):
    R=[]
    for n in range(2,13):
        for x in range((1<<(n-1))+1,1<<n,2):
            f=format(x,'b')
            if '111' in f or f>f[::-1] or covered(f,R):continue
            if test(f,side):
                for w in sorted({f,f[::-1]}):R.append((w,int(w,2)))
    rules[side]=R
    print(side,'minimal pin certificates:',[w for w,_ in R],flush=True)
Path('rowrules.txt').write_text(repr(rules))
for m,h in [(128,81),(128,84),(256,161),(256,168)]:
    print('surviving labelled H words',m,h,count(m,h,rules['H']),flush=True)
```
