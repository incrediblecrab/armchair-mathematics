```python
from itertools import combinations as C, combinations_with_replacement as CR
from collections import Counter
from functools import lru_cache
from math import gcd
import numpy as np

def parts(n,k,lo=1):
    if k==0:
        if n==0: yield ()
    else:
        for i in range(lo,n//k+1):
            for p in parts(n-i,k-1,i): yield (i,)+p

def templates():
    for c,o in [(0,1),(1,3),(2,3),(1,4),(1,5),(1,6)]:
        for p in parts(9-c*o,3):
            if c and max(p)>o: continue
            L=(o,)*c+p
            V=[]
            for j,l in enumerate(L):
                for i in range(l):
                    a=[0]*(len(L)-1+int(not c))
                    if not c: a[0]=i
                    if j: a[j-1+int(not c)]=1
                    V.append(tuple(a))
            yield c,o,p,V

def orders(o,V):
    # At a point stratum, d independent two-sum equations A*u=b/o
    # force every coordinate to have order dividing o*|det A|.
    # Compute all possible nonzero determinants by exact integer minors.
    sums={tuple(x+y for x,y in zip(a,b)) for a,b in CR(V,2)}
    normals=sorted({tuple(y-x for x,y in zip(a,b)) for a,b in C(sorted(sums),2)})
    W=np.array(normals,dtype=np.int64)
    d=len(V[0])
    determinants=set()
    if d==3:
        for i,u in enumerate(W):
            Z=np.cross(u,W[i+1:])
            if len(Z):
                determinants.update(map(int,np.unique(np.abs(Z@W.T))))
    elif d==4:
        pairs=np.array(list(C(range(len(W)),2)))
        u,v=W[pairs[:,0]],W[pairs[:,1]]
        pl=np.array([u[:,i]*v[:,j]-u[:,j]*v[:,i] for i,j in C(range(4),2)]).T
        dual=pl[:,[5,4,3,2,1,0]]*np.array([1,-1,1,1,-1,1])
        for i in range(0,len(pl),64):
            determinants.update(map(int,np.unique(np.abs(pl[i:i+64]@dual.T))))
    else:
        raise AssertionError(d)
    ns={n for a in determinants if a for n in range(9,o*a+1)
        if o*a%n==0 and n%o==0}
    return sorted(ns)

T={}
for c,o,p,V in templates():
    ns=orders(o,V)
    T[c,o,p]=ns
    print("template, #admissible point moduli, max:",
          (c,o,p),len(ns),max(ns,default=0),flush=True)

def subbits(a):
    s=a; v=1
    while s:
        v|=1<<s; s=(s-1)&a
    return v
SB=tuple(map(subbits,range(512)))
SM=1+sum(1<<(1<<i) for i in range(9))
BIG=SB[-1]^SM
@lru_cache(maxsize=16384)
def levels(M):
    E=[SB[-1]]+[0]*9
    for v in M:
        b=SB[v]&BIG; j=1
        while b:
            old=E[j]; E[j]|=b; b&=old; j+=1
    return tuple(e|SM for e in E)

def passes(n,D):
    R=[0]*n
    for i,x in enumerate(D):
        for y in D: R[(x-y)%n]|=1<<i
    E=levels(tuple(sorted(v for v in R[1:] if v.bit_count()>=2)))
    for k in range(2,10):
        count=E[k-1].bit_count()
        if k*count-4*(k-1)<513: continue
        exact=E[k-1]&BIG&~(E[k] if k<9 else 0)
        tried=set()
        while exact:
            u=exact&-exact; exact-=u; a=u.bit_length()-1
            if k*count-(k-1)*(1<<a.bit_count())<513: continue
            i=(a&-a).bit_length()-1
            J=tuple(j for j in range(9) if R[(D[i]-D[j])%n]&a==a)
            assert len(J)==k
            if J in tried: continue
            tried.add(J); z=0
            for l,j in enumerate(J):
                fresh=E[k-1]
                for b in J[:l]: fresh &= ~SB[R[(D[j]-D[b])%n]]
                z+=fresh.bit_count()
            if z>=513: return True
    return False

@lru_cache(maxsize=128)
def units(n): return tuple(a for a in range(1,n) if gcd(n,a)==1)

def canon(n,D):
    return min(tuple(sorted(a*(x-t)%n for x in D)) for a in units(n) for t in D)

ii,jj=np.array(list(C(range(9),2))).T
survivors=set()
total=Counter()
allns=sorted({n for (c,o,p),ns in T.items() if not c for n in ns})
for n in allns:
    seen=set()
    passed=set()
    for (c,o,p),ns in T.items():
        if c or n not in ns: continue
        # The three path starts are 0,b,c. An ambient automorphism
        # takes the primary step to gcd(step,n), including nonunits.
        for s in range(1,n):
            if n%s or n//s<max(3,max(p)): continue
            b,q=np.indices((n,n),dtype=np.int32).reshape(2,-1)
            keep=np.gcd(np.gcd(b,q),s)==1
            b,q=b[keep],q[keep]
            for start in range(0,len(b),4096):
                B,Q=b[start:start+4096],q[start:start+4096]
                A=np.column_stack([(t+j*s)%n for t,L in
                    zip((np.zeros_like(B),B,Q),p) for j in range(L)])
                A.sort(axis=1)
                A=A[np.all(A[:,1:]!=A[:,:-1],axis=1)]
                if not len(A): continue
                ds=A[:,jj]-A[:,ii]
                ds=np.minimum(ds,n-ds)
                ds.sort(axis=1)
                # Noninvolutory primary overlap exactly six; larger
                # noninvolutory overlaps were exhausted at seven edges.
                ok=(ds==s).sum(axis=1)==6
                seven=ds[:,6:]==ds[:,:-6]
                six=ds[:,5:]==ds[:,:-5]
                if n%2==0:
                    seven &= ds[:,6:]!=n//2
                    h=(ds==n//2).sum(axis=1)>=3
                else:
                    h=False
                ok &= ~seven.any(axis=1)
                ok &= (six&(ds[:,5:]!=s)).any(axis=1)|h
                for row in A[ok]:
                    D=tuple(map(int,row))
                    if D in seen: continue
                    seen.add(D)
                    if passes(n,D): passed.add(D)
    total["normalized path models"]+=len(seen)
    total["passed before affine reduction"]+=len(passed)
    while passed:
        D=min(passed)
        orb={tuple(sorted(a*(x-t)%n for x in D)) for a in units(n) for t in D}
        survivors.add((n,min(orb)))
        passed.difference_update(orb)
print("Acyclic six-edge templates, all two-sum point strata covered by a finite superset:",
      dict(total))
print("Above-anchor-bound affine classes by modulus:",
      sorted(Counter(n for n,D in survivors).items()))
print("Largest modulus with a passing anchor bound:",max((n for n,D in survivors),default=0))
```
