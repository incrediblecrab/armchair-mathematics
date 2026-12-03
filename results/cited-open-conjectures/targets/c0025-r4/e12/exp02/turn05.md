```python
from fractions import Fraction as F
from collections import Counter
from math import factorial, prod, lcm, gcd
import numpy as np

def exact(name,n,p,hit,mass):
    D=(1-mass)*n
    assert D.denominator==1
    D=int(D)
    print("EXACT",name,p,"missed=all except",hit,"D",D,
          "delta",F(D,n),"margin",325*D-89*n)

ly=2**8*3**7*5**6*7*11*31*37*67
th=2**15*3**10*5**3*7**2*13*19*31

# Ly: C(11)=11 x S3. In fact C(11)=11 x K by Schur-Zassenhaus.
# From 2.A11, K contains an involution with centralizer 2; thus K has
# a normal odd complement inverted by the involution, hence abelian.
# From 3.McL, K contains an element of order 3 with centralizer 3;
# consequently the odd complement has order 3.
# The normalizer induces an automizer of order 5 by Sylow congruence.
assert ly//11%11==6*5%11
exact("Ly",ly,11,"1A, 2A, the central 3-class of 3.McL, all classes of orders 11,22,33",
      F(2,11)+F(1,ly)+F(1,factorial(11))+F(1,3*898128000))

# Th: C(13)=13 x 3, with the 3-factor central in 3 x G2(3).
# All elements with 13-part nontrivial have total mass 1/13.
c3=3 * 3**6*(3**6-1)*(3**2-1)
assert th//13%13==3*12%13
exact("Th",th,13,"1A, the central 3-class of 3 x G2(3), 13A, both classes of order 39",
      F(1,13)+F(1,th)+F(1,c3))

# Resolve the previously independent sign choices in H=2_+^(1+8).A9.
# For each of the three triality modules, realize one extension as real
# orthogonal intertwiners of the extraspecial group's degree-16 rep.
# The only other extension for the same outer action is its twist by
# 2.A9 (H^2(A9,Z(E))=C2). Keep exact integer matrices up to POSITIVE
# scalars; never discard their sign.
def xor(vals):
    x=0
    for v in vals: x^=v
    return x
def lin(cols,x):
    return xor(c for i,c in enumerate(cols) if x>>i&1)
def par(x): return x.bit_count()&1
def qnat(x): return ((x.bit_count()+par(x))//2)&1
def polar(q,x,y): return q(x)^q(y)^q(x^y)
def hyp(q):
    sub=list(range(256)); U=[]; V=[]
    for _ in range(4):
        u=next(x for x in sub if x and not q(x))
        v=next(x for x in sub if not q(x) and polar(q,u,x))
        U.append(u);V.append(v)
        sub=[x for x in sub if not polar(q,u,x) and not polar(q,v,x)]
    return U,V
U,V=hyp(qnat)
def cliff(v,j):
    return xor(1<<(j^(1<<i)) for i in range(4)
               if polar(qnat,v,U[i] if j>>i&1 else V[i]))
adj=[[cliff(((1<<i)|(2<<i))&255,j) for j in range(16)] for i in range(8)]
def model(perm,side):
    if side==2:
        return [((1<<perm[j])^(1<<perm[8]))&255 for j in range(8)],qnat
    masks=[i for i in range(16) if par(i)==side]
    work=list(range(9));word=[]
    for i,a in enumerate(perm):
        j=work.index(a)
        while j>i:
            work[j-1],work[j]=work[j],work[j-1]
            word.append(j-1);j-=1
    cols=[]
    for j in masks:
        y=1<<j
        for s in word:y=lin(adj[s],y)
        cols.append(sum(((y>>j)&1)<<i for i,j in enumerate(masks)))
    return cols,lambda x:sum((x>>i&1)*(x>>masks.index(15-j)&1)
                              for i,j in enumerate(masks) if j<8)&1

I=np.eye(16,dtype=np.int64)
P=[]
for v in range(256):
    a,b=v&15,v>>4
    M=np.zeros_like(I)
    for j in range(16):M[j^a,j]=(-1)**par(j&b)
    P.append(M)
def canon(M):
    d=int(np.gcd.reduce(np.abs(M).ravel()))
    assert d
    return M//d
def intertwiner(A,q):
    u,v=hyp(q)
    def coords(y):return sum(polar(q,y,b)<<i for i,b in enumerate(v+u))
    mats=[P[coords(lin(A,x))] for x in u+v]
    proj=I.copy()
    for Z in mats[4:]:proj=(I+Z)@proj
    k=next(k for k in range(16) if proj[:,k].any())
    col=[proj[:,k]]
    for X in mats[:4]:col.extend([X@z for z in col])
    T=canon(np.stack(col,axis=1))
    assert np.array_equal(canon(T.T@T),I)
    assert all(np.array_equal(T@P[1<<i],mats[i]@T) for i in range(8))
    return T
def mpow(M,m):
    R=I.copy()
    for _ in range(m):R=canon(R@M)
    return R
def parts(n,k=1):
    if n==0:yield ()
    for i in range(k,n+1):
        for r in parts(n-i,i):yield (i,)+r

base=F(1,13)+F(1,19)+F(2,31)
for side in (0,1,2):
    even=[F(),F()]; oddhi=F()
    witnesses={p:[F(),F()] for p in (3,5,7)}
    spectra=[set(),set()]
    for typ in parts(9):
        if (9-len(typ))%2:continue
        m=lcm(*typ)
        z=prod(k**a*factorial(a) for k,a in Counter(typ).items())
        perm=[]
        for k in typ:
            i=len(perm);perm+=list(range(i+1,i+k))+[i]
        reps=[perm]
        if all(i%2 for i in typ) and len(typ)==len(set(typ)):
            sw=[1,0,2,3,4,5,6,7,8]
            reps.append([sw[perm[sw[j]]] for j in range(9)])
        ca=z*len(reps)//2
        wt=F(1,ca)
        for rep in reps:
            A,q=model(rep,side)
            if m%2:
                fx=[v for v in range(256) if lin(A,v)==v]
                inv=1+2*sum(not q(v) for v in fx if v)
                ee=1-F(inv,2*len(fx))
                oddhi+=wt*F(1,2*len(fx)*inv)
                for j in (0,1):
                    even[j]+=wt*ee
                    if ee:spectra[j].add(2*m)
                    if any(q(v) for v in fx):spectra[j].add(4*m)
                    for p in witnesses:
                        if ca%p:witnesses[p][j]+=wt*ee
                continue
            T=intertwiner(A,q)
            # The Spin(9) double cover changes the sign of the mth
            # power once per full rotation in the natural real module.
            twist=(sum((m//k)*sum(range(1,(k-1)//2+1)) for k in typ)
                   + (m//2)*(sum(k%2==0 for k in typ)//2))%2
            counts=[0,0]
            for M in P:
                R=mpow(M@T,m)
                rr=canon(R@R)
                for j in (0,1):
                    sign=(-1)**(j*twist)
                    if np.array_equal(sign*R,-I):
                        counts[j]+=1;spectra[j].add(2*m)
                    elif np.array_equal(rr,-I):
                        counts[j]+=1;spectra[j].add(4*m)
                    else:
                        assert np.array_equal(rr,I)
            for j in (0,1):
                e=wt*F(counts[j],256);even[j]+=e
                for p in witnesses:
                    if ca%p:witnesses[p][j]+=e
    for j in (0,1):
        # Only element orders with central involution t were collected.
        # Every even order occurring in Th must already occur in that set.
        compatible=(20 in spectra[j] and 36 in spectra[j]
                    and 32768%even[j].denominator==0)
        print("Th module",side,"twist",j,"even mass",even[j],
              "odd fixed upper",oddhi,"compatible",compatible,
              "p=2 delta >=",1-even[j]-oddhi,"even orders",sorted(spectra[j]))
        if compatible:
            for p in witnesses:
                b=base+witnesses[p][j]
                print("Th",p,"delta >=",b,"margin >=",th*(325*b-89))
```
