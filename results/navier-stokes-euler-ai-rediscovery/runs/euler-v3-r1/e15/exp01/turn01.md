```python
from fractions import Fraction as Q
from itertools import permutations
from collections import Counter

def orbit(d):
    return set(permutations(d))
even = orbit((1,0,-1))
odd = orbit((2,-1,-1)) | orbit((-2,1,1))
shells = [even, odd, {tuple(3*x for x in d) for d in even},
          {tuple(3*x for x in d) for d in odd}]
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))
def mul(s,v):
    return tuple(s*x for x in v)
def mode(j,d):
    l = 2**j
    return (l,)+d, (Q(dot(d,d),3*l),)+mul(-1,d)
def ip(v,w,q):
    return 3*q*q*v[0]*w[0]+dot(v[1:],w[1:])
def leray(k,v,q):
    l,d = k[0], k[1:]
    h,z = v[0], v[1:]
    if l == 0:
        dd = dot(d,d)
        if not dd: return (0,0,0,0)
        return (h,)+plus(z,mul(-Q(dot(d,z),dd),d))
    a = (3*l*h+dot(d,z))/(3*Q(l*l)+q*q*dot(d,d))
    return (h-l*a,)+plus(z,mul(-q*q*a,d))
def coeffs(j,c):
    out = {}
    for d in sorted(shells[j]):
        k,b = mode(j,d)
        for s in (1,-1):
            out[mul(s,k)]=mul(c*s,b)
    return out
def conv(A,B,q):
    raw = {}
    for k,v in A.items():
        for m,w in B.items():
            n=plus(k,m)
            t=3*n[0]*v[0]+dot(n[1:],v[1:])
            raw[n]=plus(raw.get(n,(0,0,0,0)),mul(t,w))
    return {k:z for k,v in raw.items() if any(z:=leray(k,v,q))}
def run(j,q,c,verbose=False):
    a=coeffs(j,Q(1))
    b=coeffs(j+1,c)
    W=a|b
    basis={k:v for h in range(4) for k,v in coeffs(h,Q(1)).items()}
    F=conv(W,W,q)
    R={}
    for k,v in F.items():
        z=v
        if k in basis:
            B=basis[k]
            z=plus(v,mul(-ip(v,B,q)/ip(B,B,q),B))
        if any(z): R[k]=z
    U=conv(W,R,q)
    V=conv(R,W,q)
    def fb(k):
        return plus(U.get(k,(0,0,0,0)),V.get(k,(0,0,0,0)))
    k,B=mode(j+1,sorted(shells[j+1])[0])
    gain=ip(F[k],B,q)/ip(B,B,q)
    feed=ip(fb(k),B,q)/ip(B,B,q)
    check=sum(ip(w,fb(k),q) for k,w in W.items())+sum(ip(w,w,q) for w in R.values())
    assert check==0
    if verbose:
        print("nonzero F counts by (|axial level|, transverse norm²):",
              sorted(Counter((abs(k[0]),dot(k[1:],k[1:])) for k in F).items()))
        print("nonzero R counts:",
              sorted(Counter((abs(k[0]),dot(k[1:],k[1:])) for k in R).items()))
    return gain,feed,feed/gain**2
for j in (0,1):
    for c in (Q(1),Q(1,2)):
        for q in (Q(1),Q(3,4)**8,Q(0)):
            G,D,B=run(j,q,c,verbose=c==1 and q==1)
            print("parity",j,"child amplitude",c,"q",q,
                  "gain,feedback,feedback/gain²",
                  (G,D,B) if q in (0,1) else tuple(map(float,(G,D,B))))
```
