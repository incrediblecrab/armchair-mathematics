```python
from pathlib import Path
from tempfile import mkdtemp
work = Path(mkdtemp(prefix="degree8256_"))
src = r'''
import numpy as np
from math import comb
from sympy import primerange

def cols(r, h, p):
    b = [(-1)**i * comb(r,i) % p for i in range(r+1)]
    a = np.array([[b[k-t] if 0 <= k-t <= r else 0 for t in range(4)]
                  for k in range(h+1)], dtype=np.int64)
    return -a, a[::-1]

def subsets(A,p):
    z = np.zeros((1 << len(A),4),dtype=np.int64)
    for i,c in enumerate(A):
        z[1<<i:2<<i] = (z[:1<<i]+c)%p
    return z

def key(z,p):
    return ((z[:,0]*p+z[:,1])*p+z[:,2])*p+z[:,3]

def hits(keys, wanted):
    order = np.argsort(keys)
    sk = keys[order]
    lo = sk.searchsorted(wanted)
    cnt = sk.searchsorted(wanted,side="right")-lo
    i = np.repeat(np.arange(len(lo)),cnt)
    j = order[lo[i]+np.arange(len(i))-np.repeat(np.cumsum(cnt)-cnt,cnt)]
    return i,j

def oldsum(A,m,p):
    z = np.zeros((len(m),4),dtype=np.int64)
    for s in range(0,len(A),8):
        tab = subsets(A[s:s+8],p)
        z += tab[(m >> s) & (len(tab)-1)]
    return z

def initial(n):
    w = 0
    for p in reversed(list(primerange(8209,n-2))):
        h = n-p
        a,b = cols(h-3,h,p)
        g = h+1-w
        if w == 0:
            L,R = hits(key(subsets(b,p),p),key((-subsets(a[1:],p))%p,p))
            L = 2*L
        else:
            base = oldsum(a[:w],L,p)+oldsum(b[:w],R,p)
            x,y = subsets(a[w:],p),subsets(b[w:],p)
            if g <= 7:
                table = (x[:,None,:]+y[None,:,:]).reshape(-1,4)%p
                i,j = hits(key(table,p),key((-base)%p,p))
                L,R = L[i]+((j>>g)<<w),R[i]+((j&((1<<g)-1))<<w)
            else:
                aa,bb = [],[]
                for i,z in enumerate(base):
                    s,t = hits(key(y,p),key((-x-z)%p,p))
                    aa.extend((L[i]+(s<<w)).tolist())
                    bb.extend((R[i]+(t<<w)).tolist())
                L,R = np.array(aa,dtype=np.int64),np.array(bb,dtype=np.int64)
        w=h+1
        assert np.any((L==0)&(R==0))
        assert not np.any((oldsum(a,L,p)+oldsum(b,R,p))%p)
        print(n,p,w,len(L),flush=True)
    return w,[(int(l),int(r)) for l,r in zip(L,R)]
'''
(work/"start.py").write_text(src)
exec(src)
import json
print("workspace",work,flush=True)
for n in range(8256,8262):
    w,states=initial(n)
    (work/f"seed{n}.json").write_text(json.dumps([w,states]))
ps=list(reversed(list(primerange(6400,8210))))
print("large endpoint gaps",[(p,q,p-q) for p,q in zip(ps,ps[1:]) if p-q>=20])
for a in (2,3,4,5):
    print("first primes below (n-3)/a",a, list(reversed(list(primerange(8253//a-65,8259//a+1)))))
```
