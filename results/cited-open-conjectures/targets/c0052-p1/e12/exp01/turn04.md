```python
from functools import cache
from math import comb
from collections import Counter
import numpy as np

# Use the prefix gamma basis itself: p=x-1, q=y^2+z^2, s=yz.
# Its coefficients on reachable prefixes are nonnegative by Theorem 1.7
# and x^h=(1+p)^h. This avoids treating a downward-opening orbit row
# as though it were an upward-opening quadratic.
O = [[(a,b,c) for a in range(6) for b in range(e,11,2)
      for c in range(e,b+1,2) if 2*a+b+c <= 10] for e in (0,1)]
G = [[(a,(b-c)//2,c) for a,b,c in ss] for ss in O]
change, inverse = [], []
for e in (0,1):
    B = np.zeros((len(O[e]),len(O[e])),dtype=object)
    for i,(a,k,l) in enumerate(G[e]):
        for j in range((k+1)//2,k+1):
            B[i,O[e].index((a,l+2*j,l+2*(k-j)))] = comb(k,j)
    I = np.eye(len(O[e]),dtype=object)
    J = B-I
    V = I-J+J@J
    assert np.array_equal(B@V,I) and np.array_equal(V@B,I)
    change.append(B)
    inverse.append(V)

@cache
def entry(h,b,c,B,C,r):
    H = h+b+c+r-B-C
    ds = (B+C-b-c,b+r-B,c+r-C)
    if H<0 or min(ds)<0 or any(d%2 for d in ds):
        return 0
    diag,off = [],[]
    for v,d in zip((H,B,C),ds):
        k=d//2
        diag.append(comb(v+k,k))
        off.append(comb(v+k-1,k-1) if k else 0)
    x,y,z=diag
    i,j,k=off
    return x*y*z-x*j*k-y*i*k-z*i*j-2*i*j*k

@cache
def mat(r,e):
    f=e^(r%2)
    D=np.zeros((len(O[e]),len(O[f])),dtype=object)
    for i,(a,b,c) in enumerate(O[e]):
        for j,(A,B,C) in enumerate(O[f]):
            if 2*A+B+C < 2*a+b+c:
                continue
            for h in range(a+1):
                H=h+b+c+r-B-C
                if H<A:
                    continue
                v=entry(h,b,c,B,C,r)
                if b!=c:
                    v+=entry(h,c,b,B,C,r)
                D[i,j]+=(-1)**(a-h)*comb(a,h)*comb(H,A)*v
    Q=change[e]@D@inverse[f]
    assert min(Q.flat)>=0
    return Q

T=np.zeros((len(G[1]),3),dtype=object)
for j in range(3):
    T[G[1].index((0,4-2*j,2*j+1)),j]=1

def tails(beta=(),size=0,F=T):
    yield beta,size,F
    for r in range(1,12-size):
        yield from tails((r,)+beta,size+r,mat(r,1^((size+r)%2))@F)

def stack(r0,e):
    # Constant basis changes preserve the orbit-entry degree bound 15.
    L=[mat(r0+2*n,e) for n in range(17)]
    first=[]
    while len(L)>1:
        first.append(L[0])
        L=[b-a for a,b in zip(L,L[1:])]
    assert not np.any(L[0])
    return np.vstack(first)

stacks={(r0,e):stack(r0,e) for r0 in (12,13) for e in (0,1)}
grid=[(1,4),(1,3),(1,2),(1,1),(1,6),(2,5),(2,7),(3,8),(3,7),
      (3,4),(1,5),(2,9),(1,8),(1,10),(2,3),(3,5)]
cert=Counter()
deg=Counter()
special=[]
problems=[]
margin={}
base={9:[],11:[]}

def check(mode,beta,r,D):
    # D[j,i,:] is the j-th forward difference of state i at n=0.
    # A finite check uses just j=0.
    a,b,c=D[:,:,0],D[:,:,1],D[:,:,2]
    nz=np.any(D!=0,axis=(0,2))
    qpos=(c[0]>0)&np.all(c>=0,axis=0)
    deg[mode,"zero"]+=int(np.sum(~nz))
    deg[mode,"positive quadratic"]+=int(np.sum(qpos))
    if np.any(nz & ~qpos):
        for i in np.flatnonzero(nz & ~qpos):
            deg[mode,"other"]+=1
            if len(problems)<12:
                e=1^((sum(beta)+r)%2)
                problems.append((mode,beta,r,G[e][i],"leading",c[:,i].tolist()))
    for p,q in grid:
        V=q*q*a-p*q*b+p*p*c
        if np.all(V<=0):
            cert[mode,p,q]+=1
            if (p,q)!=(1,4):
                special.append((mode,beta,r,p,q))
            if np.any(nz):
                top=int(np.max(V[0,nz]))
                key=(mode,p,q)
                margin[key]=max(margin.get(key,top),top)
                deg[mode,"nonzero rows touching separator at base"]+=int(np.sum(V[0,nz]==0))
            return
    cert[mode,"unresolved"]+=1
    if len(problems)<12:
        problems.append((mode,beta,r,"no separator"))

for beta,size,F in tails():
    if size in base:
        a,b,c=F[G[0].index((0,0,0))]+F[G[0].index((1,0,0))]
        assert min(a,b,c)>0 and b*b>4*a*c
        base[size].append((b*b-4*a*c,beta,(a,b,c)))
    for r in range(12-size,12):
        e=1^((size+r)%2)
        check("finite",beta,r,(mat(r,e)@F)[None,:,:])
    for r0 in (12,13):
        e=1^((size+r0)%2)
        check("all n",beta,r0,(stacks[r0,e]@F).reshape(16,len(G[e]),3))

print("small N: counts and minimum discriminant witnesses",
      {n:(len(v),min(v)) for n,v in base.items()})
print("gamma-basis separator counts:",dict(cert))
print("row degree and equality checks:",dict(deg))
print("maximum scaled evaluation over nonzero rows at base:",margin)
print("exceptions to first choice -1/4 (mode,beta,r or r0,p,q):",special)
print("unresolved:",problems)
```
