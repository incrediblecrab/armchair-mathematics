```python
from math import comb
from functools import cache
from itertools import accumulate, batched, combinations_with_replacement
from collections import Counter
import numpy as np

@cache
def tails(m):
    row = [1]
    for j in range(1, m+1):
        row.append(row[-1]*(m+1-j)//j)
    return tuple(accumulate(row))

@cache
def H(m,d):
    if d < 0:
        return 0
    k = d & 1
    return tails(m-k)[min(m-k,d//2)] << k

@cache
def bench(n,p,q):
    return max((H(m,m-p)*H(n-m,n-m-q),m) for m in range(p,n-q+1))

# Each row in the batch is an independent split. Offsets x,y can
# each increase by 0,1,2 when moving one layer away from the center.
def solve(L,U,V,W,c,trace=False):
    stages = []
    for i in range(c//2,-1,-1):
        k = c-2*i+1
        g = L[:,:k,None]*W[:,None,:k]
        if k>1:
            g += U[:,:k,None]*V[:,None,:k]
        g *= comb(c,i)
        if i<c//2:
            h = np.zeros((len(L),k,k-2),dtype=g.dtype)
            for x in range(3):
                dst = h[:,x:x+k-2,:]
                np.maximum(dst,f,out=dst)
            hh = np.zeros_like(g)
            for y in range(3):
                dst = hh[:,:,y:y+k-2]
                np.maximum(dst,h,out=dst)
            g += hh
        f = g
        if trace:
            stages.append(f[0])
    return f.max(axis=(1,2)), stages

@cache
def side(m,t,maxd):
    s = m-t
    low = tuple(H(m,s-x) for x in range(maxd+1))
    high = tuple(H(m,s+x) for x in range(maxd+1))
    base = low[0]
    for x,(l,h) in enumerate(zip(low,high)):
        assert 2*l*h <= (l+h)*base
        assert x==0 or l+h>=low[x-1]+high[x-1]
    return low,high

def bigsolve(p,q,a,c,b,trace=False):
    sides = side(a,p,c)+side(b,q,c)
    v,stages = solve(*(np.array([z],dtype=object) for z in sides),c,trace)
    v = int(v[0])
    if not trace:
        return v
    x,y = map(int,np.unravel_index(stages[-1].argmax(),stages[-1].shape))
    D,E = [None]*(c+1),[None]*(c+1)
    for i in range(c//2+1):
        D[i],D[c-i] = a-p-x,a-p+x
        E[i],E[c-i] = b-q-y,b-q+y
        if i<c//2:
            prev = stages[-2-i]
            x,y = max(((u,w) for u in range(max(0,x-2),min(x,prev.shape[0]-1)+1)
                              for w in range(max(0,y-2),min(y,prev.shape[1]-1)+1)),
                      key=prev.__getitem__)
    assert v == sum(comb(c,i)*H(a,D[i])*H(b,E[c-i]) for i in range(c+1))
    cert = []
    for i,j in combinations_with_replacement(range(c+1),2):
        u,z,w,h = D[i],D[j],E[c-i],E[c-j]
        if min(u,z,w,h)<0:
            continue
        r = max(0,a-(u+z+1)//2)+max(0,i+j-c)
        s = max(0,b-(w+h+1)//2)+max(0,c-i-j)
        assert r>=p and s>=q
        cert.append((i,j,r,s))
    return v,D,E,cert

def witness(p,q,a,c,b):
    v,D,E,cert = bigsolve(p,q,a,c,b,True)
    B,m = bench(a+b+c,p,q)
    assert v>B
    print("STRICT WIN (p,q,a,c,b)",(p,q,a,c,b),"F,B,m",v,B,m,
          "D",D,"E",E,"rank certificate",cert,flush=True)
    raise SystemExit

def screen(cases,label):
    hist=Counter()
    for p,q,a,c,b in cases:
        L,U=side(a,p,c)
        V,W=side(b,q,c)
        # With M=(high+low)/(2*base), T=(high-low)/(2*base),
        # side() verifies M>=1 nondecreasing and T^2>=M(M-1).
        # Thus M1*M2-T1*T2 <= max(M1,M2), at any feasible offsets.
        cap = comb(c,c//2)*L[0]*V[0] if c%2==0 else 0
        for i in range((c+1)//2):
            d=c-2*i
            cap+=comb(c,i)*max((L[d]+U[d])*V[0],(V[d]+W[d])*L[0])
        B,_=bench(a+c+b,p,q)
        edge=max(H(a+c,a+c-p)*V[0],L[0]*H(b+c,b+c-q))
        assert edge<=min(B,cap)
        hist['splits']+=1
        if cap>B:
            hist['cap>B']+=1
            v=bigsolve(p,q,a,c,b)
            hist['DP=edge among cap>B']+=v==edge
            hist['DP=B among cap>B']+=v==B
            assert v>=edge and cap>=v
            if v>B:
                witness(p,q,a,c,b)
    print(label,dict(hist),flush=True)

for z in [(2,13,2,5,41),(2,9,2,5,29),(2,7,14,31,167)]:
    p,q,a,c,b=z
    v,D,E,_=bigsolve(*z,True)
    print("envelope false-positive followup",z,"actual",v,"B and m",bench(a+b+c,p,q),
          "D endpoints",(D[0],D[-1]),"E endpoints",(E[0],E[-1]),flush=True)

screen(((p,q,p+s,c,q+t)
        for p,q in ((2,2),(2,7),(4,4),(4,12),(8,12),(12,25),
                    (24,24),(24,48),(64,64),(64,127),(127,255))
        for s in (0,1,2,5,12,23,48,95,160)
        for t in (0,1,2,5,12,23,48,95,160)
        for c in (3,6,9,16,31,48,65,96,129)),
       "previous larger grid, exact resolution of every envelope excess")

# Avoid relying on the envelope at all for the complete small grid.
N=48
lookup=np.zeros((N+1,3*N+1),dtype=np.uint64)
for m in range(1,N+1):
    for d in range(-N,2*N+1):
        lookup[m,N+d]=H(m,d)
hist=Counter()
for c in range(1,N-3):
    off=np.arange(c+1)
    cases=((p,q,a,b) for a in range(2,N-c-1) for b in range(2,N-c-a+1)
           for p in range(2,min(a,b)+1) for q in range(p,b+1)
           if p!=q or a<=b)
    for group in batched(cases,192):
        p,q,a,b=np.array(group).T
        def arrays(m,t):
            s=(N+m-t)[:,None]
            return lookup[m[:,None],s-off],lookup[m[:,None],s+off]
        L,U=arrays(a,p)
        V,W=arrays(b,q)
        v,_=solve(L,U,V,W,c)
        edge=np.maximum(lookup[a+c,N+a+c-p]*V[:,0],L[:,0]*lookup[b+c,N+b+c-q])
        B=np.array([bench(a+b+c,p,q)[0] for p,q,a,b in group],dtype=np.uint64)
        assert np.all(v>=edge)
        hist['splits']+=len(group)
        hist['DP=edge']+=int(np.sum(v==edge))
        hist['DP=B']+=int(np.sum(v==B))
        for j in np.flatnonzero(v>B):
            p0,q0,a0,b0=group[j]
            witness(p0,q0,a0,c,b0)
print("direct DP for all n<=48, private blocks large enough, up to exchange",
      dict(hist),flush=True)

screen(((p,q,p+s,c,q+t)
        for p in (2,3,4,8) for q in (p,2*p,3*p+1,6*p+1,12*p+1,24*p+1,48*p+1)
        for s in (0,2,4,8,14,24,32) for t in range(0,129,4) for c in range(3,34,2)),
       "targeted even/even/odd grid for the parity of all previous envelope excesses")
```
