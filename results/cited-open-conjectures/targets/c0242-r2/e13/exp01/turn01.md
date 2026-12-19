```python
from itertools import product
from math import comb, isqrt
from collections import Counter
import numpy as np

n = 8197
cuts = [n-p for p in range(n, n//2, -1)
        if all(p % q for q in range(2, isqrt(p)+1))]
print("cuts:", len(cuts), "first:", cuts[:35], "last:", cuts[-5:])
print("wide gaps (previous cut, gap, next two gaps):",
      [(a,b-a,tuple(y-x for x,y in zip(cuts[i+1:i+3],cuts[i+2:i+4])))
       for i,(a,b) in enumerate(zip(cuts,cuts[1:])) if b-a >= 24])

N = n-3
end = list(range(7)) + list(range(n-6,n+1))
def window_row(t,p):
    return [(-1)**(N-k+t) * (comb(N,k-t) % p) % p
            if 0 <= k-t <= N else 0 for k in end]
rows = [(p,window_row(t,p)) for p in (8191,2) for t in range(4)]
assert all(N % p == N % p for p,_ in rows)
# The omitted coefficients vanish: modulo 8191 the operator is
# (T^8191-1)(T-1)^3; modulo 2 it is (T^8192+1)(T^2+1).
prefixes = Counter()
for bits in product(range(2),repeat=14):
    if all(sum(x*y for x,y in zip(bits,row)) % p == 0 for p,row in rows):
        d = tuple(bits[k]-bits[-1-k] for k in range(7))
        prefixes[d] += 1
print("endpoint counts:",dict(prefixes))
P = sorted({max(d,tuple(-v for v in d)) for d in prefixes})
assert len(P)==3

def coeff(r,p):
    b = 1
    a, c = [], []
    for k in range(r+1):
        a.append(b)
        c.append(b*k*(r-k)%p)
        if k<r:
            b = -b*(r-k)*pow(k+1,-1,p)%p
    return np.array([a,c],dtype=np.int64)

def sums(C,p):
    v=np.zeros((2,1),dtype=np.int32)
    for col in C.T:
        col=col.astype(np.int32)[:,None]
        v=np.concatenate(((v-col)%p,v,(v+col)%p),axis=1)
    return v

def digits(code,g):
    v=[]
    for _ in range(g):
        code,t=divmod(int(code),3)
        v.append(t-1)
    return tuple(v)

peak=(len(P),6)
for a,r in zip(cuts,cuts[1:]):
    p=n-r
    g=r-a
    # Stop at a reproducible frontier before materializing a large join.
    h=max(0,min(g,(g+int(np.log(max(1,len(P)))/np.log(3)))//2))
    if (3**max(h,g-h)>1800000 or len(P)*3**(g-h)>3500000
        or len(P)*3**g > 25000*p*p):
        print("frontier:",a,"next:",r,"gap:",g,"prefixes:",len(P))
        break
    C=coeff(r,p)
    L=sums(C[:,a+1:a+1+h],p)
    key=L[0]*p+L[1]
    order=key.argsort()
    key=key[order]
    R=sums(C[:,a+1+h:],p)
    out=[]
    for d in P:
        x,y=(-C[:,:a+1]@np.array(d,dtype=np.int64))%p
        targets=((int(x)-R[0])%p)*p+(int(y)-R[1])%p
        lo=np.searchsorted(key,targets)
        hi=np.searchsorted(key,targets,side='right')
        for j in np.flatnonzero(lo<hi):
            tail=digits(j,g-h)
            for i in order[lo[j]:hi[j]]:
                out.append(d+digits(i,h)+tail)
    P=out
    if len(P)>peak[0]:
        peak=len(P),r
    if r<150 or len(P)>100 or g>=18:
        print("r",r,"count",len(P))
print("peak:",peak)
if len(P)<=12:
    for d in P:
        b=Counter(d).most_common(1)[0][0]
        print("prefix length",len(d),"base",b,"exceptions",
              [(k,v) for k,v in enumerate(d) if v!=b][:60])
```
