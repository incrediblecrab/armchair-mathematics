```python
from math import comb, isqrt
from itertools import product
from collections import Counter
import numpy as np

# Close the finite exceptions in the 1+q search by reconstructing h from
# selected LAYER VALUES, rather than enumerating its Newton coefficients.
# All reductions here take place in F_1009; a genuine ternary polynomial
# maps to a solution, and {-1,0,1} injects into the field.
ell = 1009
primes = [r for r in range(2,601)
          if all(r%k for k in range(2,isqrt(r)+1))]
assert all(ell%k for k in range(2,isqrt(ell)+1))

def cap(q):
    N=1<<q
    a=sum(comb(q,k)*abs(q-2*k) for k in range(q+1))
    b=0
    d=(a*a-1)//(N*N)
    for k in range(q//2,-1,-1):
        v=q-2*k
        w=comb(q,k)*(1 if v==0 else 2)
        a-=w*v
        b+=w
        if b<N:
            d=max(d,(a*a-1)//(N*N-b*b))
    return d

def two_periods(q,d):
    r,s=[r for r in primes if r>max(2,d)][:2]
    return s<=q and q-s+1+min(r,q-s+1)>=d

def stencil(n,r):
    a=[1]; s=1; m=0
    while n:
        n,h=divmod(n,r)
        for _ in range(h):
            a=[v-w for v,w in zip([0]*s+a,a+[0]*s)]
            m+=1
        s*=r
    return a,m

def solution_space(q,d):
    # Work in the (d+1)-dimensional Newton-coordinate space. An exact
    # annihilator in the shift E need only be imposed on d+1 translates,
    # or all available translates if there are fewer.
    V=np.array([[comb(k,j)%ell for j in range(d+1)] for k in range(q+1)],
               dtype=np.int64)
    piv={}
    def insert(z):
        z=z%ell
        for j in range(len(z)):
            if not z[j]:
                continue
            if j not in piv:
                piv[j]=z*pow(int(z[j]),-1,ell)%ell
                return
            z=(z-z[j]*piv[j])%ell
    seen=set()
    def ann(a):
        if tuple(a) in seen:
            return
        seen.add(tuple(a))
        L=min(q+2-len(a),d+1)
        if L<=0:
            return
        T=sum(c*V[j:j+L] for j,c in enumerate(a) if c)%ell
        for z in T:
            insert(z)
    for r in reversed(primes):
        if r>q or r==2:
            continue
        for n in range(1,q+1):
            a,m=stencil(n,r)
            if (1<<m)>=r:
                continue
            if n>d:
                # The stencil is congruent to Delta^n mod r; with ternary
                # entries its integer output has absolute value <= 2^m.
                ann(a)
            elif (2<<m)<r:
                # Th mod r is a polynomial in k of degree <= d-n when
                # d-n<r, since Delta^n lowers every Newton index by n.
                # Th lies in [-2^m,2^m]. The product of its differences
                # from those 2^(m+1)+1 residues must vanish identically
                # if it has strictly more roots than its degree.
                length=min(r,q-n+1)
                if (d-n)*((2<<m)+1)<length:
                    ann([v-w for v,w in zip([0]+a,a+[0])])
            if len(piv)==d:
                return np.ones((q+1,1),dtype=np.int64),[0]
    free=[j for j in range(d+1) if j not in piv]
    K=np.zeros((d+1,len(free)),dtype=np.int64)
    K[free]=np.eye(len(free),dtype=np.int64)
    for j in sorted(piv,reverse=True):
        K[j]=(-piv[j]@K)%ell
    H=V@K%ell
    # Select independent layer rows and normalize them to the identity.
    U=H.copy(); idx=[]
    for j in range(len(free)):
        i=next(i for i in range(q+1) if i not in idx and U[i,j])
        c=U[:,j].copy()*pow(int(U[i,j]),-1,ell)%ell
        U=(U-np.outer(c,U[i]))%ell
        U[:,j]=c
        idx.append(i)
    assert np.array_equal(U[idx],np.eye(len(free),dtype=np.int64))
    return U,idx

def strict(A,B,N,k,e):
    if not A or not B:
        return False
    s=max(0,k-e)
    if (e*B)**2>=s*A*A:
        return A*A+e*B*B>N*N*e
    margin=N*N*(e+s)-A*A-s*B*B
    return margin<0 or (2*A*B)**2*s>margin**2

def degree(v):
    v=list(v); e=-1
    for j in range(len(v)):
        if v[0]:
            e=j
        v=[b-a for a,b in zip(v,v[1:])]
    return e

def check(q,d,U):
    dim=U.shape[1]; N=1<<q
    w=[comb(q,k) for k in range(q+1)]
    S=[q-2*k for k in range(q+1)]
    kaxis=max(r for r in primes if r<=q+1)-1
    if q in (3,9):
        # The prime-window bound alone is slightly too small at 3 and 9.
        kaxis=min(degree(v) for v in product((0,1),repeat=q+1)
                  if sum(c*s*x for c,s,x in zip(w,S,v))!=0)
    assert sum(c*abs(s) for c,s in zip(w,S))**2<=N*N*kaxis
    nonconst=refine=0
    for z in product((-1,0,1),repeat=dim):
        if max(z)==min(z):
            continue
        v=U@np.array(z,dtype=np.int64)%ell
        if np.any((v>1)&(v<ell-1)):
            continue
        h=[int(x) if x<2 else -1 for x in v]
        e=degree(h)
        if e>d:
            continue
        nonconst+=1
        B=abs(sum(c*x for c,x in zip(w,h)))
        zero=[i for i in range(q+1) if not h[i]]
        A=sum(w[i]*abs(S[i]) for i in zero)
        if not strict(A,B,N,kaxis,e):
            continue
        refine+=1
        if len(zero)>18:
            return nonconst,refine,("too many free g values",len(zero),h)
        for signs in product((-1,1),repeat=len(zero)):
            g=[0]*(q+1)
            for i,s in zip(zero,signs):
                g[i]=s
            A=abs(sum(c*s*x for c,s,x in zip(w,S,g)))
            if strict(A,B,N,max(degree(g),e),e):
                return nonconst,refine,("HIT",g,h,A,B)
    return nonconst,refine,None

hist=Counter(); special=[]; left=[]
for q in range(2,501):
    d=cap(q)
    if two_periods(q,d):
        hist['two periods']+=1
        continue
    U,idx=solution_space(q,d)
    dim=len(idx)
    hist['dimension '+str(dim)]+=1
    if dim==1:
        continue
    if dim>12:
        left.append((q,d,dim))
        continue
    n,r,issue=check(q,d,U)
    if n:
        special.append((q,d,dim,n,r))
    if issue is not None:
        left.append((q,d,dim,issue))
print("frequency:",dict(hist),flush=True)
print("actual nonconstant h: (q,d,free layers,number,refinements)",special,flush=True)
print("unresolved:",left,flush=True)
```
