```python
# Each run has a fresh filesystem. This search is self-contained.
import random, time, math, sys
from functools import lru_cache
import numpy as np
import sympy as sp

@lru_cache(None)
def gaussian(n,k,q):
    if k==0 or k==n: return 1
    return gaussian(n-1,k-1,q)+q**k*gaussian(n-1,k,q)

def factor(r,kind,n):
    if kind=="PG":
        return list(range(r+1)), [[gaussian(j,i,n) for i in range(j+1)] for j in range(r+1)]
    return list(range(r+1)), [[math.comb(j if j<r else n,i) if i<j else 1 for i in range(j+1)] for j in range(r+1)]

def pair_poly(a,b,cap):
    # For proper flats of the truncation the lower interval is an
    # unmodified product. The aggregate Möbius functions factor there.
    A,Z=a; B,W=b
    def inv(z):
        u=[]
        for j,row in enumerate(z):
            u.append([-sum(row[k]*u[k][i] for k in range(i,j)) for i in range(j)]+[1])
        return u
    U,V=inv(Z),inv(W)
    m,n=A[-1],B[-1]
    flats=[(i,j) for i in A for j in B if i+j<cap]
    def makeh(r,terms):
        h=[0]*max(1,r)
        u=0
        for d,c,h0 in terms:
            if d==r: h[0]=c
            for k,v in enumerate(h0):
                if d>=2:
                    t=c*v
                    for e in range(k+1,k+d): h[e]+=t
        return h
    H={}
    for i,j in flats:
        if i+j==0: H[i,j]=[1];continue
        H[i,j]=makeh(i+j,((i+j-s-t,abs(U[i][s]*V[j][t]),H[s,t])
                     for s in range(i+1) for t in range(j+1) if s+t<i+j))
    # Möbius values in the truncated upper intervals must be recomputed.
    # Row of Z^{-1} for the new top = minus top row times inverse proper block.
    top={p:0 for p in flats}
    for i,j in flats:
        mult=Z[m][i]*W[n][j]
        for s in range(i+1):
            for t in range(j+1): top[s,t]-=mult*U[i][s]*V[j][t]
    return makeh(cap,((cap-i-j,abs(top[i,j]),H[i,j]) for i,j in flats))

def gamma(h):
    d=len(h)-1
    assert h==h[::-1]
    g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*math.comb(d-2*j,i-j) for j,v in enumerate(g)))
    return g

def gap(g):
    if len(g)==3:
        return (g[1]**2/(4*g[0]*g[2]))**0.5-1
    d=len(g)-1; z=math.log(g[0]); slope=(math.log(g[-1])-z)/d
    u=[math.log(c)-z-i*slope for i,c in enumerate(g)]
    roots=np.roots([math.exp(v-max(u)) for v in u[::-1]])
    if any(abs(v.imag)>1.e-7*abs(v) for v in roots): return -1
    l=sorted(math.log(abs(v)) for v in roots)
    return min(y-x for x,y in zip(l,l[1:]))

def certify(g):
    x=sp.Symbol("x")
    p=sp.Poly.from_list(g[::-1],x)
    return [(f.degree(),f.count_roots(-sp.oo,0),e) for f,e in p.sqf_list()[1]]

rng=random.Random(310)
def draw(r):
    if rng.randrange(2): return (r,"PG",rng.choice([2,3,7,31,257,1009,65537]))
    return (r,"U",rng.choice([r,r+1,r+2,2*r,5*r,61*r,4001*r]))
start=time.monotonic(); best={}; checked=0; seen=set()
assert pair_poly(factor(2,"U",2),factor(2,"U",2),3)==[3,11,3]
for it in range(12000):
    r=rng.randint(5,15)
    a=rng.randint(1,r); b=rng.randint(max(1,r-a),r)
    A,B=draw(a),draw(b)
    key=(tuple(sorted([A,B])),r)
    if key in seen: continue
    seen.add(key)
    h=pair_poly(factor(*A),factor(*B),r); g=gamma(h); s=gap(g); checked+=1
    if s<0:
        cert=certify(g)
        if any(deg!=nr for deg,nr,e in cert):
            print("COUNTEREXAMPLE:",key,h,g,cert,flush=True);break
    if s>=0 and (r not in best or s<best[r][0]):
        best[r]=(s,key,tuple(g[:3]))
    if time.monotonic()-start>145: break
print("distinct truncated direct sums tested:",checked)
for r in sorted(best): print(r,best[r][:2])
```


