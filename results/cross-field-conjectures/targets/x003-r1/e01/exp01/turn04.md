```python
from itertools import product
from math import gcd
from fractions import Fraction
from time import monotonic
import numpy as np

# Search larger cyclic moduli by constructing bases with five shortest vectors:
# u,v,w,u+v,u+w all have norm d. No assumption on v+w or u+v+w.
def norm(x):
    return np.abs(x).sum(axis=-1)

def shell(d):
    return np.array([(x,y,z) for x in range(-d,d+1)
                     for y in range(abs(x)-d,d-abs(x)+1)
                     for z in {d-abs(x)-abs(y), abs(x)+abs(y)-d}], dtype=np.int64)

def coefs(h):
    return (c for c in product(*(range(-int(x),int(x)+1) for x in h))
            if c>(0,0,0) and gcd(*c)==1)

def exact(B,C,m,upper):
    hs = upper*np.abs(C).max(axis=1)//m
    return min([upper]+[int(norm(c@B)) for c in coefs(hs)])

def xgcd(a,b):
    if not b:
        return abs(a), (1 if a>=0 else -1), 0
    g,s,t = xgcd(b,a%b)
    return g,t,s-(a//b)*t

def certify(B,C,m,d,e):
    k = next(i for i in range(3) if gcd(*map(int,C[:,i]))==1)
    w = [0]*3
    for v in C.tolist():
        _,s,t = xgcd(w[k],v[k])
        w = [s*x+t*y for x,y in zip(w,v)]
    assert w[k]==1
    a,b = [w[i]%m for i in range(3) if i!=k]
    def ctr(x):
        return (x+m//2)%m-m//2
    P = [(m,(m,0,0))]
    for y in range(-d,d+1):
        for z in range(abs(y)-d,d-abs(y)+1):
            if y or z:
                x = ctr(-a*y-b*z)
                P.append((abs(x)+abs(y)+abs(z),(x,y,z)))
    Q = [(m,(m,0,0),0)]
    for j in range(1,min(m//2,e)+1):
        v = (j,ctr(a*j),ctr(b*j))
        Q.append((sum(map(abs,v)),v,j))
    assert min(P)[0]==d and min(Q)[0]==e
    print("CERT",(m,a,b,d,e),Fraction(d*e,m),min(P),min(Q),flush=True)

def scan(d,counts):
    S = shell(d)
    for u in S[(S[:,0]>=S[:,1])&(S[:,1]>=S[:,2])&(S[:,2]>=0)]:
        V = S[norm(S+u)==d]
        # v and -u-v give the same lattice and exchange two of the five contacts.
        # Keep the lexicographically smaller choice, independently for v and w.
        t = 2*V+u
        V = V[(t[:,0]<0)|((t[:,0]==0)&((t[:,1]<0)|((t[:,1]==0)&(t[:,2]<=0))))]
        uv = np.cross(u,V)
        n = len(V)
        batch = max(1,min(n,60000//max(n,1)))
        for start in range(0,n,batch):
            stop = min(n,start+batch)
            det = np.abs(uv[start:stop] @ V.T)
            # If lambda(K)=d and the product is >=3, packing on both sides
            # requires 19*d^3/108 <= det <= 4*d^3/19.
            i,j = np.nonzero((108*det>=19*d**3)&(19*det<=4*d**3)&
                             (np.arange(start,stop)[:,None]<np.arange(n)))
            if not len(i):
                continue
            m = det[i,j]
            i += start
            v,w = V[i],V[j]
            X,Y,Z = np.cross(v,w),-uv[j],uv[i]
            cyc = (np.gcd(np.gcd(np.abs(X),np.abs(Y)),np.abs(Z))==1).any(axis=1)
            counts[0] += int(cyc.sum())
            keep = cyc & (d*np.minimum.reduce([norm(X),norm(Y),norm(Z)])>3*m)
            v,w,X,Y,Z,m = (s[keep] for s in (v,w,X,Y,Z,m))
            if not len(m):
                continue
            # Exact upper-bound screens using additional primal/dual vectors.
            keep = (norm(v+w)>=d)&(norm(v-w)>=d)&(norm(u+v+w)>=d)
            v,w,X,Y,Z,m = (s[keep] for s in (v,w,X,Y,Z,m))
            for s,t,r in ((1,1,0),(1,-1,0),(0,1,1),(0,1,-1),(1,0,1),(1,0,-1),
                          (1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)):
                if not len(m):
                    break
                keep = d*norm(s*X+t*Y+r*Z)>3*m
                v,w,X,Y,Z,m = (a[keep] for a in (v,w,X,Y,Z,m))
            counts[1] += len(m)
            for vi,wi,xi,yi,zi,mi in zip(v,w,X,Y,Z,m):
                B,C = np.stack((u,vi,wi)),np.stack((xi,yi,zi))
                mi = int(mi)
                if exact(B,C,mi,d)!=d:
                    continue
                e = exact(C,B,mi,int(norm(C).min()))
                if d*e>3*mi:
                    certify(B,C,mi,d,e)
                    return True
    return False

t0 = monotonic()
counts = [0,0]
for d in range(28,181,2):
    if scan(d,counts):
        break
    if d%10==0 or monotonic()-t0>195:
        print("completed all even d=28 through",d,"modulus ceiling",4*d**3//19,
              "cyclic basis trials in packing window",counts[0],
              "survived short-vector screens",counts[1],"wins",0,
              "seconds",int(monotonic()-t0),flush=True)
    if monotonic()-t0>195:
        break
```
