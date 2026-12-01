```python
# Put a second geometry in a k-flat of a projective geometry, in generic
# projective position within that flat (over a transcendental extension).
# Unlike subfield enrichment, the two geometries need not share any points.
from math import comb,log,exp
from functools import lru_cache
import random,time,numpy as np,sympy as sp

@lru_cache(None)
def gb(n,k,q):
    if k<0 or k>n:return 0
    if not k or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

def rows(kind,k,q):
    if kind=="PG":return [[gb(i,j,q) for j in range(i+1)] for i in range(k+1)]
    if kind=="AG":return [[1]+[q**(i-j)*gb(i-1,j-1,q) for j in range(1,i+1)] for i in range(k+1)]
    return [[comb(q if i==k else i,j) for j in range(i)]+[1] for i in range(k+1)]

def gam(r,k,q,B):
    # Unsaturated flats are U+V for old rational flat U and new flat V,
    # with t+rank(V)<k, t=dim(U intersect the distinguished flat).
    # Below one of these, the lattice is PG(dim U,q) x [0,V].
    # Saturated flats contain the entire distinguished flat.
    E=gb(r,1,q)+B[-1][1]
    bits=r*E.bit_length()+2; b=1<<bits
    Q=[1,1]
    for j in range(2,r+1):Q.append(Q[-1]-b*Q[-2])
    sQ=[(-1 if d%2==0 else 1)*z for d,z in enumerate(Q)]
    F={}
    for i in range(r):
        for j in range(k):
            if i+j>=r:break
            F[i,j]=sum(sQ[i+j-u-v]*gb(i,u,q)*z*F[u,v]
                       for u in range(i+1) for v,z in enumerate(B[j]) if u+v<i+j) if i+j else 1
    Fs={}
    for d in range(k,r+1):
        W=[0]*d
        for t in range(k):
            for l in range(d-k+1):
                i=t+l
                # Choose a rational i-space with intersection dimension t.
                a=gb(k,t,q)*gb(d-k,l,q)*q**((k-t)*l)
                for j in range(k-t):W[i+j]+=a*B[-1][j]*F[i,j]
        for u in range(k,d):W[u]+=gb(d-k,u-k,q)*Fs[u]
        Fs[d]=sum(sQ[d-i]*w for i,w in enumerate(W))
    for n in range(5,r+1):
        z=sum((1 if (n-i)%2 else -1)*Q[n-i-1]*w for i,w in enumerate(W[:n]))
        g=[]
        for _ in range((n-1)//2+1):
            g.append(z&(b-1)); z>>=bits
        assert z==0 and min(g)>0
        yield n,g

def certify(g):
    d=len(g)-1; scale=(log(g[0])-log(g[-1]))/d
    a=[log(c)+i*scale for i,c in enumerate(g)]
    roots=sorted(abs(z)*exp(scale) for z in np.roots([exp(v-max(a)) for v in a[::-1]]))
    for j in range(d-1):
        v,w=float((roots[j]*roots[j+1])**.5).as_integer_ratio()
        z=g[-1]; h=1
        for c in g[-2::-1]:
            h*=w; z=-v*z+c*h
        if z*(-1)**(j+1)<=0:break
    else:return True,min((v-u)/v for u,v in zip(roots,roots[1:]))
    p=sp.Poly.from_list(g[::-1],sp.Symbol("t"))
    return sum(m for _,m in p.intervals())==d,0

start=time.monotonic(); rng=random.Random(63112); cnt=done=0; best=(2,None)
while done<4000 and time.monotonic()-start<135:
    r=rng.randint(5,17); k=rng.randint(2,r)
    q=rng.choice([2,4,11,101,1009]); kind=rng.choice(["U","AG","PG"])
    p=rng.choice([k,2*k,100,10**5,10**10]) if kind=="U" else rng.choice([2,5,31,257,1009,65537])
    for n,g in gam(r,k,q,rows(kind,k,p)):
        ok,sep=certify(g)
        if not ok:
            print("COUNTEREXAMPLE:",r,k,q,kind,p,n,g,flush=True)
            raise SystemExit
        if sep<best[0]:best=(sep,(r,k,q,kind,p,n))
        cnt+=1
    done+=1
print(done,"generic enrichments;",cnt,"truncation polynomials certified;",best)
```
