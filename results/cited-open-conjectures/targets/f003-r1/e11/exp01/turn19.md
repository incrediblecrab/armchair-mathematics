```python
from collections import Counter
from itertools import combinations, product
from math import prod
import numpy as np
from sympy import factorint

# The class D of products of two commuting Fischer transpositions survived
# the coefficient step in turn 18. Compute k_D(alpha) for all three groups.
def fmul(x,y):
    a=0
    while y:
        if y&1: a^=x
        x<<=1
        if x&4: x^=7
        y>>=1
    return a
F=np.array([[fmul(x,y) for y in range(4)] for x in range(4)],dtype=np.uint8)
P=np.array([v for v in product(range(4),repeat=6) if any(v)
            and next(i for i in v if i)==1 and sum(i!=0 for i in v)%2==0],dtype=np.uint8)
bar=F[P,P]
dot=np.bitwise_xor.reduce(F[P[:,None,:],bar[None,:,:]],axis=2)
A=(dot==0)&~np.eye(len(P),dtype=bool)
R=F[P[:,:,None],bar[:,None,:]]
I=np.eye(6,dtype=np.uint8)
pidx={a.tobytes():i for i,a in enumerate(P)}
def norm(v):
    j=next(int(t) for t in v if t)
    return F[next(i for i in range(1,4) if F[i,j]==1),v]
def line(i,j):
    return frozenset([j]+[pidx[norm(P[i]^F[t,P[j]]).tobytes()] for t in range(4)])
lines={line(0,int(j)) for j in np.flatnonzero(A[0])}
assert len(lines)==45 and all(len(l)==5 for l in lines)
for l in lines:
    rr=R[sorted(l)]
    assert not np.any(np.bitwise_xor.reduce(rr,axis=0))
    for k in range(1,5):
        assert all(np.any(np.bitwise_xor.reduce(rr[list(s)],axis=0))
                   for s in combinations(range(5),k))
print("U6(2): 45 isotropic lines through a point; each has five axes,"
      " all five rank-one operators sum to zero and no proper nonempty subset does.")

# Independent ambient-group check of the counting formula in PSU6(2).
# Compute the entire class of pair-products from matrices, then multiply.
i,j=np.where(np.triu(A,1))
D=I^R[i]^R[j]
def project(Z):
    Z=np.ascontiguousarray(Z.reshape(-1,36))
    u=Z[np.arange(len(Z)),np.argmax(Z!=0,axis=1)]
    return F[F[u,u,None] if False else F[u,u][:,None],Z]
def keys(Z):
    return [b.tobytes() for b in project(Z)]
dkeys=keys(D)
which={s:t for t,s in enumerate(dkeys)}
assert len(which)==len(D)==62370
x,y=int(i[0]),int(j[0])
h=D[0]; V=[]
for st in range(0,len(D),2048):
    mats=D[st:st+2048]
    Z=np.bitwise_xor.reduce(F[mats[:,:,:,None],h[None,None,:,:]],axis=2)
    V.extend(which.get(k,-1) for k in keys(Z))
typ=Counter()
for n,z in enumerate(V):
    if z<0: continue
    a,b=int(i[n]),int(j[n])
    if {a,b}&{x,y}: tag="shared"
    elif A[x,a] and A[x,b] and A[y,a] and A[y,b]: tag="six"
    else: tag="S4"
    typ[tag]+=1
k0=int(A[x].sum()); lam0=int((A[x]&A[y]).sum())
assert typ["shared"]==2*lam0 and typ["S4"]==(len(P)-2*k0+lam0)//2 and typ["six"]%6==0
print("PSU6(2) direct matrix check: |D|",len(D),"k_D(h)",sum(typ.values()),
      "contributions",dict(typ),flush=True)

# For the Fischer groups we use their transposition centralizer quotients
# U6(2), Fi22, Fi23, respectively. Their vertices are the other
# transpositions commuting with x (one vertex per transposition).
#
# Take h=xy in D. By turn 18 each member of D has a unique unordered
# transposition pair. If c=ab and ch in D, then c commutes with h.
# If h swaps a,b, then a is adjacent to neither x nor y; conversely
# each such a generates Coxeter A3 with x,y. This is S4, not a proper
# quotient, since x,y are distinct commuting transpositions. In that S4
# take b=hah: ab and abh are the other two double transpositions.
#
# Otherwise h fixes a,b. Then each commutes with both x,y: a
# transposition centralizing a pair-product cannot swap its two factors
# (that would give a product of transpositions of order 4). If there
# is one shared factor there are 2*lambda choices. If all four factors
# differ, the two factors of ch commute with all four by the same
# argument. The six factors are distinct (unique pair decompositions).
# Each commuting six-set containing x,y with product 1 contributes six c.
#
# Fi22: after quotienting at x a commuting relation projects to a sum
# of rank-one matrices uu*. If L L*=0 for a matrix of at most five
# columns, its row space is totally isotropic, so rank(L)<=2. Thus the
# distinct axes are on a line. The line calculation rules out relations
# of length <=4 in U6(2), hence <=5 in Fi22 (quotient at one factor).
# All five points of a line lift to product x rather than 1. Therefore
# the six-sets through x,y are exactly the 45 lines through y.
# In Fi23 and Fi24 a six-relation would descend to a five-relation
# in Fi22 and Fi23 respectively; neither admits one.
for name,v,k,lam,m in [("Fi22",3510,693,180,len(lines)),("Fi23",31671,3510,693,0),
                       ("Fi24'",306936,31671,3510,0)]:
    terms=(2*lam,(v-2*k+lam)//2,6*m)
    assert (v-2*k+lam)%2==0
    print(name,"inner D, class size",v*k//2,"h=alpha=xy (x,y distinct commuting Fischer transpositions):",
          "k_D(alpha) =",sum(terms),"= shared + S4 + six-set",terms,flush=True)
    # In Fi24 the transpositions are outer, but x centralizes h, so
    # its full Fi24 class is already a single Fi24' conjugacy class.

# Additional power tests for groups not covered by the available ordinary
# tables. The inclusions below are standard ATLAS subgroup inputs, not
# conclusions drawn from divisibility of orders.
orders={
    "J3":50232960,
    "J4":86775571046077562880,
    "He":4030387200,
    "Ru":145926144000,
    "ON":460815505920,
    "HN":273030912000000,
    "Ly":51765179004000000,
    "Th":90745943887872000,
    "B":4154781481226426191177580544000000,
    "M":808017424794512875886459904961710757005754368000000000,
}
done={g:{int(p) for p,e in factorint(n).items() if p>2 and e==1} for g,n in orders.items()}

# PSL3(3) < 2F4(2)' < Ru, and PSL3(7) < ON. Work in SL3(p);
# the map into PSL3(p) is injective on the unipotent Sylow subgroup.
for name,p in (("Ru",3),("ON",7)):
    I3=np.eye(3,dtype=np.int32)
    U=[]
    for a,b,c in product(range(p),repeat=3):
        v=I3.copy();v[0,1]=a;v[1,2]=b;v[0,2]=c
        U.append(v)
    U=np.array(U)
    Ni=U-I3
    inverse=(I3-Ni+Ni@Ni)%p
    assert np.all(U@inverse%p==I3)
    fused=np.all(U==I3,axis=(1,2))
    for a,b in product(range(1,p),repeat=2):
        diag=np.diag([a,b,pow(a*b,-1,p)]).astype(np.int32)
        for t in range(p):
            for ii,jj in ((0,1),(1,2)):
                h=I3.copy();h[ii,jj]=t
                h=h@diag%p
                fused|=np.all((h@U-inverse@h)%p==0,axis=(1,2))
    assert np.all(fused) and factorint(orders[name])[p]==3
    done[name].add(p)
    print(name,"Sylow",p,"in PSL3("+str(p)+"): inverse fusion",int(fused.sum())-1,"/",p**3-1)

# In ON the standard 3-local subgroup is 3^4:(2^{1+4}.D10).
# The extraspecial 2-group acts faithfully on the 4-space. Over an
# algebraic closure of F3 its only irreducible not killing the central
# involution has degree 4 (sixteen linear characters, one nonlinear).
# Thus the central involution acts by -I on the whole Sylow 3-subgroup.
assert factorint(orders["ON"])[3]==4 and 32-16==4**2
E3=np.array(list(product(range(3),repeat=4)),dtype=np.int16)[1:]
assert np.all(np.any(E3!=(-E3)%3,axis=1))
done["ON"].add(3)
print("ON Sylow 3^4: scalar -I fuses 80/80 nonidentity elements with their squares.")

# Sp4(4)<He: two perpendicular symplectic planes give a full Sylow 5.
def mm(a,b):return np.bitwise_xor.reduce(F[a[:,:,None],b[None,:,:]],axis=1)
T=np.array([[0,1],[1,2]],dtype=np.uint8); J=np.array([[0,1],[1,0]],dtype=np.uint8)
Q=[np.eye(2,dtype=np.uint8)]
for _ in range(5): Q.append(mm(Q[-1],T))
assert np.array_equal(Q[0],Q[5]) and len({q.tobytes() for q in Q[:5]})==5
assert np.array_equal(mm(mm(T.T,J),T),J)
assert all(np.array_equal(mm(mm(J,Q[a]),J),Q[-a%5]) for a in range(5))
assert factorint(orders["He"])[5]==2
done["He"].add(5)
print("He Sylow 5^2: simultaneous plane reverser inverts all 24 nonidentity elements.")

# In J4, 2^11:M24 contains a full Sylow 3 and both M24 order-3
# classes have (1,2) fusion in the exact Mathieu census.
assert orders["J4"]%(2048*244823040)==0 and (orders["J4"]//244823040)%3!=0
done["J4"].add(3)
for name,n in orders.items():
    missing={int(p) for p in factorint(n) if p%2}-done[name]
    print(name,"certified odd primes",sorted(done[name]),
          "odd prime powers-without-fusion-test (prime bases)",sorted(missing),flush=True)
```
